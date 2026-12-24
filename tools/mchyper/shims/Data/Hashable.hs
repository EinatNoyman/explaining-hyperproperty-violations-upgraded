-- Minimal stand-in for Data.Hashable.hash; MCHyper only uses it to build short
-- display labels for formulas (Logic.show_friendly), never for semantics.
module Data.Hashable (hash) where
import Data.Char (ord)

hash :: String -> Int
hash = foldl (\h c -> (h * 31 + ord c) `mod` 1000003) 7
