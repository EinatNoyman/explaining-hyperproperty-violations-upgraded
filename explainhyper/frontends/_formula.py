"""Formula syntaxes: hq (the -f default) <-> MCHyper s-expression <-> each checker.

`-f` is read as hq by default (`-formulaFormat mchyper` keeps the old
s-expression input). Internally the MCHyper s-expression stays the single
working form: an hq formula is parsed here and rendered to it once
(`to_mchyper`), after which the engine (Translator.mchyper_pipeline) and every
front end run unchanged. A front end that must hand the formula to an external
checker renders it from the s-expression again (the Renderer classes).

Both hq dialects are accepted, and may even be mixed:

    AutoHyper   forall A. forall B. G({"out"_A} <-> {"out"_B})
                atoms "a"_A, {a}_A, {"a"}_A, {"a"_A}, *a*_A; negation !
    HyperQB     Forall A . Forall B . G(out[A] = out[B])
                atoms a[A]; negation ~

Operators, loosest first: <->, -> (right-assoc), | (|| \\/), & (&& /\\),
U R W (right-assoc), the unary ! ~ G F X, then = (equality of two
propositions). `=` and `<->` both become MCHyper's Eq. Only Boolean
propositions are supported -- the explainer is propositional -- so a comparison
with a number ({"x"_A=0}, x[A] = 3) is refused rather than approximated.

Rendering from the *s-expression* rather than from the spot output is
deliberate: the spot form is prefix-notation and already desugared, whereas the
s-expression still has the structure (`Implies`, `Eq`, the quantifier prefix)
that other checkers want to see.
"""

import os
import re

PATH_IDS = "ABCDEFGH"

_TOKEN = re.compile(r'\(|\)|"[^"]*"|[^\s()]+')

_QUANTIFIERS = ("Forall", "Exists")


class FormulaError(Exception):
    pass


def tokenize(text):
    return _TOKEN.findall(text)


def parse(text):
    """MCHyper s-expression -> (quantifiers, body).

    Body nodes: ('ap', name, trace_id) | ('const', 0|1) | (op, [child, ...]).
    """
    tokens = tokenize(text)
    pos = [0]

    def peek():
        return tokens[pos[0]] if pos[0] < len(tokens) else None

    def take():
        tok = peek()
        if tok is None:
            raise FormulaError("unexpected end of formula")
        pos[0] += 1
        return tok

    def node():
        tok = take()
        if tok == "(":
            inner = node()
            while peek() == ")":
                take()
                return inner
            # several children inside one paren group
            children = [inner]
            while peek() != ")":
                children.append(node())
            take()
            return children[0] if len(children) == 1 else ("seq", children)
        if tok == "AP":
            name = take().strip('"')
            return ("ap", name, take())
        if tok == "Const":
            return ("const", 1 if take() == "True" else 0)
        if tok in ("Neg", "G", "F", "X"):
            return (tok, [node()])
        if tok in ("And", "Or", "Implies", "Eq", "Neq", "Until", "Release", "WUntil"):
            return (tok, [node(), node()])
        raise FormulaError("unsupported token %r" % tok)

    quantifiers = []
    while True:
        while peek() == "(":
            take()
        if peek() in _QUANTIFIERS:
            quantifiers.append(take())
            continue
        break
    # rewind one '(' so the body parser sees a balanced expression
    pos[0] -= 1
    if pos[0] < 0 or tokens[pos[0]] != "(":
        pos[0] += 1
    body = node()
    if not quantifiers:
        raise FormulaError("formula has no trace quantifier")
    return quantifiers, body


class Renderer(object):
    """Base renderer. Subclasses define the surface syntax of one checker."""

    quantifier = {"Forall": "forall", "Exists": "exists"}
    #: how one quantifier is spelled; HyperQB's grammar wants a space before
    #: the dot ("Forall A ."), AutoHyper's does not ("forall A.")
    quantifier_format = "%s %s."
    unary = {"Neg": "!", "G": "G ", "F": "F ", "X": "X "}
    binary = {"And": "&", "Or": "|", "Implies": "->", "Until": "U",
              "Release": "R", "WUntil": "W"}

    def atom(self, name, trace_id):
        raise NotImplementedError

    def equality(self, left, right):
        raise NotImplementedError

    def render(self, text):
        quantifiers, body = parse(text)
        prefix = " ".join(
            self.quantifier_format % (self.quantifier[q], PATH_IDS[i])
            for i, q in enumerate(quantifiers))
        return "%s\n%s\n" % (prefix, self.expr(body))

    def expr(self, node):
        kind = node[0]
        if kind == "ap":
            return self.atom(node[1], int(node[2]))
        if kind == "const":
            return "true" if node[1] else "false"
        if kind in self.unary:
            return "%s(%s)" % (self.unary[kind], self.expr(node[1][0]))
        if kind in ("Eq", "Neq"):
            left, right = node[1]
            rendered = self.equality(left, right)
            return "!(%s)" % rendered if kind == "Neq" else rendered
        if kind in self.binary:
            left, right = node[1]
            return "(%s %s %s)" % (self.expr(left), self.binary[kind], self.expr(right))
        raise FormulaError("cannot render node %r" % (kind,))


class AutoHyperRenderer(Renderer):
    """AutoHyper syntax: atoms are `{"name"_A}`, equality is `<->`."""

    def atom(self, name, trace_id):
        return '{"%s"_%s}' % (name, PATH_IDS[trace_id])

    def equality(self, left, right):
        return "(%s <-> %s)" % (self.expr(left), self.expr(right))


class HyperQbRenderer(Renderer):
    """HyperQB .hq syntax: atoms are `name[A]`, equality is `=`, negation `~`."""

    quantifier = {"Forall": "Forall", "Exists": "Exists"}
    quantifier_format = "%s %s ."
    unary = {"Neg": "~", "G": "G ", "F": "F ", "X": "X "}

    def atom(self, name, trace_id):
        return "%s[%s]" % (name, PATH_IDS[trace_id])

    def equality(self, left, right):
        return "(%s = %s)" % (self.expr(left), self.expr(right))


# -- hq -> the same tree ----------------------------------------------------------

_HQ_QUANTIFIER = re.compile(r'\s*(forall|exists|Forall|Exists)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\.')
_HQ_TOKEN = re.compile(r'''\s*(?:
      (?P<brace>\{[^{}]*\})
    | (?P<string>"[^"]*")
    | (?P<star>\*[^*]*\*)
    | (?P<bit>\#b[01](?![0-9]))
    | (?P<op><->|->|&&|\|\||/\\|\\/|[()!~&|=\[\]])
    | (?P<name>[A-Za-z_][A-Za-z0-9_.]*)
    | (?P<number>[0-9]+)
    )''', re.X)
_IDENT = re.compile(r'[A-Za-z_][A-Za-z0-9_.]*$')

_NOT_BOOLEAN = ("%s compares a signal with a number; only Boolean propositions "
                "are supported (the explainer is propositional)")


def _hq_tokens(text):
    tokens, pos = [], 0
    while pos < len(text):
        if not text[pos:].strip():
            break
        match = _HQ_TOKEN.match(text, pos)
        if not match:
            raise FormulaError("unexpected character %r in %r" % (text[pos], text.strip()))
        tokens.append((match.lastgroup, match.group(match.lastgroup)))
        pos = match.end()
    return tokens


class _HqParser(object):
    """Recursive descent over hq tokens, producing parse()'s tree shape."""

    UNARY = {"!": "Neg", "~": "Neg", "G": "G", "F": "F", "X": "X"}
    TEMPORAL = {"U": "Until", "R": "Release", "W": "WUntil"}
    AND = ("&", "&&", "/\\")
    OR = ("|", "||", "\\/")

    def __init__(self, text, traces):
        self.tokens = _hq_tokens(text)
        self.pos = 0
        self.traces = traces              # trace variable -> index

    def peek(self, offset=0):
        i = self.pos + offset
        return self.tokens[i] if i < len(self.tokens) else (None, None)

    def take(self):
        tok = self.peek()
        if tok[0] is None:
            raise FormulaError("unexpected end of formula")
        self.pos += 1
        return tok

    def expect(self, value):
        kind, tok = self.take()
        if tok != value:
            raise FormulaError("expected %r, found %r" % (value, tok))

    def is_op(self, *values):
        kind, tok = self.peek()
        return kind in ("op", "name") and tok in values

    def parse(self):
        node = self.equiv()
        if self.peek()[0] is not None:
            raise FormulaError("unexpected %r after the formula" % (self.peek()[1],))
        return node

    def equiv(self):
        node = self.implies()
        while self.is_op("<->"):
            self.take()
            node = ("Eq", [node, self.implies()])
        return node

    def implies(self):
        node = self.disjunction()
        if self.is_op("->"):
            self.take()
            node = ("Implies", [node, self.implies()])
        return node

    def disjunction(self):
        node = self.conjunction()
        while self.is_op(*self.OR):
            self.take()
            node = ("Or", [node, self.conjunction()])
        return node

    def conjunction(self):
        node = self.temporal()
        while self.is_op(*self.AND):
            self.take()
            node = ("And", [node, self.temporal()])
        return node

    def temporal(self):
        node = self.unary()
        kind, tok = self.peek()
        if kind == "name" and tok in self.TEMPORAL:
            self.take()
            node = (self.TEMPORAL[tok], [node, self.temporal()])
        return node

    def unary(self):
        kind, tok = self.peek()
        # G/F/X are operators unless they name a HyperQB proposition: X[A]
        if tok in self.UNARY and not (kind == "name" and self.peek(1)[1] == "["):
            self.take()
            return (self.UNARY[tok], [self.unary()])
        return self.comparison()

    def comparison(self):
        node = self.primary()
        if self.is_op("="):
            self.take()
            node = ("Eq", [node, self.primary()])
        return node

    def trace(self, var, where):
        if var not in self.traces:
            raise FormulaError("%s uses trace variable %r, which no quantifier binds"
                               % (where, var))
        return str(self.traces[var])

    def suffix(self, where):
        """The `_A` after an AutoHyper atom -> trace index."""
        kind, tok = self.take()
        if kind != "name" or not tok.startswith("_") or len(tok) < 2:
            raise FormulaError("expected a trace suffix like _A after %s" % where)
        return self.trace(tok[1:], where)

    def primary(self):
        kind, tok = self.take()
        if kind == "op" and tok == "(":
            node = self.equiv()
            self.expect(")")
            return node
        if kind == "number":
            raise FormulaError(_NOT_BOOLEAN % ("the formula",))
        if (kind == "name" and tok in ("true", "TRUE")) or tok == "#b1":
            return ("const", 1)
        if (kind == "name" and tok in ("false", "FALSE")) or tok == "#b0":
            return ("const", 0)
        if kind == "name" and self.is_op("["):             # HyperQB: a[A]
            self.take()
            var = self.take()[1]
            self.expect("]")
            return ("ap", tok, self.trace(var, "%s[%s]" % (tok, var)))
        if kind == "string":                                 # "a"_A
            return ("ap", tok.strip('"'), self.suffix(tok))
        if kind == "star":                                   # *a*_A
            name = tok[1:-1].strip()
            if not _IDENT.match(name):
                raise FormulaError(_NOT_BOOLEAN % (tok,))
            return ("ap", name, self.suffix(tok))
        if kind == "brace":
            inner = tok[1:-1].strip()
            after = self.peek()
            if after[0] == "name" and after[1].startswith("_"):   # {a}_A, {"a"}_A
                name = inner.strip('"')
                if not _IDENT.match(name):
                    raise FormulaError(_NOT_BOOLEAN % (tok,))
                return ("ap", name, self.suffix(tok))
            # {"a"_A} or {"a"_A = "b"_B}: an expression over suffixed atoms
            if re.search(r'=\s*-?[0-9]|[0-9]\s*=', inner):
                raise FormulaError(_NOT_BOOLEAN % (tok,))
            return _HqParser(inner, self.traces).parse()
        raise FormulaError("unexpected %r" % (tok,))


def parse_hq(text):
    """hq text -> (quantifiers, body), the same shape parse() returns."""
    quantifiers, traces, pos = [], {}, 0
    while True:
        match = _HQ_QUANTIFIER.match(text, pos)
        if not match:
            break
        word, var = match.groups()
        if var in traces:
            raise FormulaError("trace variable %r is quantified twice" % var)
        traces[var] = len(quantifiers)
        quantifiers.append("Forall" if word.lower() == "forall" else "Exists")
        pos = match.end()
    if not quantifiers:
        raise FormulaError("an hq formula starts with its quantifiers, e.g. "
                           "'forall A. forall B. ...' or 'Forall A . Forall B . ...'")
    if re.match(r'\s*[AE]\s+[A-Za-z_][A-Za-z0-9_]*\s*\.', text[pos:]):
        raise FormulaError("trajectory quantifiers ('A t .' / 'E t .') belong to "
                           "asynchronous HyperLTL, which is not supported; the "
                           "explainer works on synchronous HyperLTL")
    return quantifiers, _HqParser(text[pos:], traces).parse()


def render_mchyper(quantifiers, body):
    """(quantifiers, body) -> MCHyper s-expression, e.g.
    Forall (Forall (G (Eq (AP "out" 0) (AP "out" 1))))"""
    def expr(node):
        kind = node[0]
        if kind == "ap":
            return '(AP "%s" %s)' % (node[1], node[2])
        if kind == "const":
            return "(Const %s)" % ("True" if node[1] else "False")
        return "(%s %s)" % (kind, " ".join(expr(child) for child in node[1]))
    text = expr(body)
    for quantifier in reversed(quantifiers):
        text = "(%s %s)" % (quantifier, text)
    return text[1:-1]


def to_mchyper(text, fmt="hq"):
    """The -f argument -> the MCHyper s-expression the engine works on.

    `text` may also be the path of a file holding the formula (e.g. a .hq file).
    `fmt` is "hq" (the CLI default) or "mchyper" (passed through unchanged).
    """
    if "\n" not in text and os.path.isfile(text):
        with open(text) as handle:
            text = handle.read()
    if fmt == "mchyper":
        return text.strip()
    if fmt != "hq":
        raise FormulaError("unknown formula format %r" % fmt)
    return render_mchyper(*parse_hq(text))
