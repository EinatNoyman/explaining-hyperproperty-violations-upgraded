#!/usr/bin/env bash
# Install MCHyper (+ ABC and the Aiger tools it drives) so that
#   explain_hyper.py -frontend mchyper -aag X.aag -f "..."
# can run it live, with no recorded counterexample.
#
# MCHyper is a 2015-era prototype, so three things are adapted -- all kept in
# tools/mchyper/ and applied here, never edited into upstream by hand:
#   * mchyper.py is Python 2; mchyper-py3.patch ports it to Python 3.
#   * Its Haskell needs the `hashable` and `MissingH` packages only for two
#     trivial helpers (a display hash, `replace`, `startswith`); shims/ supplies
#     them so no cabal/Hackage access is needed.
#   * A GHC is required. If `ghc` is not on PATH:
#         conda create -n mchyper -c conda-forge ghc && conda activate mchyper
#
# Layout (mchyper.py finds its tools relative to itself, so these are siblings):
#   $PREFIX/MCHyper   $PREFIX/aiger   $PREFIX/abc          (PREFIX default ~/opt)
# Idempotent: every step is skipped if already done.
set -euo pipefail

PREFIX="${1:-$HOME/opt}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p "$PREFIX"; cd "$PREFIX"

command -v ghc >/dev/null || { echo "error: ghc not found on PATH (see header)"; exit 1; }
for t in git gcc make curl; do command -v "$t" >/dev/null || { echo "error: $t not found"; exit 1; }; done

[ -d MCHyper ] || git clone --depth 1 https://github.com/reactive-systems/MCHyper.git

if (cd MCHyper && git apply --check -R "$HERE/mchyper/mchyper-py3.patch" 2>/dev/null); then
  echo "python3 port already applied"
else
  (cd MCHyper && git apply "$HERE/mchyper/mchyper-py3.patch")
fi

if [ ! -x aiger-1.9.4/aigtoaig ]; then
  [ -f aiger.tar.gz ] || curl -fsSL -o aiger.tar.gz https://fmv.jku.at/aiger/aiger-1.9.4.tar.gz
  tar xzf aiger.tar.gz
  (cd aiger-1.9.4 && { ./configure.sh >/dev/null 2>&1 || ./configure >/dev/null 2>&1; } && make >/dev/null)
fi
ln -sfn aiger-1.9.4 aiger

[ -d abc ] || git clone --depth 1 https://github.com/berkeley-abc/abc.git
[ -x abc/abc ] || (cd abc && make -j"$(nproc)" ABC_USE_NO_READLINE=1 abc)

[ -x MCHyper/src/Main ] || (cd MCHyper/src && ghc -O1 -i"$HERE/mchyper/shims" Main.hs -o Main)

# Smoke test: the README's own example must report a counterexample.
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
(cd "$tmp" && python3 "$PREFIX/MCHyper/mchyper.py" \
   -f 'Forall (AP "select<0>" 0)' \
   "$PREFIX/MCHyper/case-studies/quantifier-alternation_2019/bakery/good_bakery.atom.nondet2.aag" \
   -pdr -cex) | grep -q "Counterexample found" \
  && echo "MCHyper OK: $PREFIX/MCHyper/mchyper.py" \
  || { echo "error: smoke test did not find the expected counterexample"; exit 1; }
