-- Minimal stand-in for the MissingH functions MCHyper uses (replace, startswith).
module Data.String.Utils (replace, startswith) where
import Data.List (isPrefixOf)

startswith :: String -> String -> Bool
startswith = isPrefixOf

replace :: String -> String -> String -> String
replace old new = go
  where
    n = length old
    go [] = []
    go s@(c:cs)
      | not (null old) && old `isPrefixOf` s = new ++ go (drop n s)
      | otherwise = c : go cs
