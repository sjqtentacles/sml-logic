(* Tests for sml-logic: parser/pretty-printer, truth tables, decision
   procedures, and NNF/CNF/DNF.

   Reference vectors:
     - a -> a            is a tautology
     - a & !a            is a contradiction
     - De Morgan         !(a & b) === !a | !b
     - truth table of a & b has exactly 1 true row out of 4
     - CNF / DNF / NNF preserve the truth table (cross-checked with equiv). *)

structure Tests =
struct
  open Harness
  structure L = Logic

  fun trueRows p = List.length (List.filter (fn (_, v) => v) (L.truthTable p))

  (* structural CNF check: conjunction of clauses, each a disjunction of
     literals (Var / Not Var / constants). *)
  fun isLiteral (L.Var _) = true
    | isLiteral (L.Not (L.Var _)) = true
    | isLiteral L.TrueP = true
    | isLiteral L.FalseP = true
    | isLiteral _ = false
  fun isClause (L.Or (a, b)) = isClause a andalso isClause b
    | isClause q = isLiteral q
  fun isCNF (L.And (a, b)) = isCNF a andalso isCNF b
    | isCNF q = isClause q

  fun runAll () =
    let
      open L
      val () = section "parse: structure & precedence"
      val () = check "a & b" (parse "a & b" = And (Var "a", Var "b"))
      val () = check "! > & > | > ->"
                 (parse "a & b | !c -> d"
                  = Imp (Or (And (Var "a", Var "b"), Not (Var "c")), Var "d"))
      val () = check "-> right associative"
                 (parse "a -> b -> c" = Imp (Var "a", Imp (Var "b", Var "c")))
      val () = check "& left associative"
                 (parse "a & b & c" = And (And (Var "a", Var "b"), Var "c"))
      val () = check "<-> parses" (parse "a <-> b" = Iff (Var "a", Var "b"))
      val () = check "alt operators (~ && || =>)"
                 (parse "~a && b || c => d"
                  = parse "!a & b | c -> d")
      val () = check "parens override" (parse "a & (b | c)" = And (Var "a", Or (Var "b", Var "c")))
      val () = check "constants 1/0" (parse "1 & 0" = And (TrueP, FalseP))
      val () = check "true/false words" (parse "true | false" = Or (TrueP, FalseP))

      val () = section "parse: errors"
      val () = checkRaises "dangling &" (fn () => parse "a &")
      val () = checkRaises "unbalanced (" (fn () => parse "(a")
      val () = checkRaises "trailing tokens" (fn () => parse "a b")
      val () = checkRaises "bad operator" (fn () => parse "a -< b")

      val () = section "pretty + round trip"
      val () = checkString "pretty a & b" ("a & b", pretty (And (Var "a", Var "b")))
      val () = checkString "pretty nested"
                 ("a & b | !c -> d",
                  pretty (Imp (Or (And (Var "a", Var "b"), Not (Var "c")), Var "d")))
      val () = checkString "pretty !(a & b)"
                 ("!(a & b)", pretty (Not (And (Var "a", Var "b"))))
      val rt = ["a & b | !c -> d", "a -> b -> c", "a <-> b <-> c", "!(a | b) & c"]
      val () = check "parse o pretty o parse = parse"
                 (List.all (fn s => parse (pretty (parse s)) = parse s) rt)

      (* names `parse` cannot read bare are quoted *)
      val () = checkString "pretty quotes a keyword name"
                 ("\"true\" & a", pretty (And (Var "true", Var "a")))
      val () = checkString "pretty escapes quote and backslash"
                 ("!\"a\\\"b\\\\c\"", pretty (Not (Var "a\"b\\c")))
      val () = checkString "pretty leaves identifiers bare" ("_x1", pretty (Var "_x1"))
      val () = check "odd names round-trip"
                 (List.all (fn s => (parse (pretty (Var s)) = Var s) handle Parse _ => false)
                    ["true", "false", "p'", "", "1", "1a", "a b", "a & b", "\"", "\\",
                     "\\\"", "a\nb", "truer"])
      val () = checkRaises "unterminated quoted name" (fn () => parse "\"ab")
      val () = checkRaises "quoted name ending in backslash" (fn () => parse "\"ab\\")
      val () = checkRaises "unknown escape in quoted name" (fn () => parse "\"a\\nb\"")

      val () = section "vars (sorted, unique)"
      val () = checkStringList "sorted unique"
                 (["a", "b", "c"], vars (parse "c & a | b & a"))
      val () = checkStringList "constants have no vars" ([], vars (parse "1 -> 0"))

      val () = section "eval"
      fun e1 "a" = true | e1 "b" = false | e1 _ = false
      val () = checkBool "a & b under {a=T,b=F}" (false, eval e1 (parse "a & b"))
      val () = checkBool "a | b" (true, eval e1 (parse "a | b"))
      val () = checkBool "a -> b" (false, eval e1 (parse "a -> b"))
      val () = checkBool "b -> a" (true, eval e1 (parse "b -> a"))
      val () = checkBool "a <-> b" (false, eval e1 (parse "a <-> b"))
      val () = checkBool "!b" (true, eval e1 (parse "!b"))

      val () = section "truth table"
      val () = checkInt "a & b has 4 rows" (4, List.length (truthTable (parse "a & b")))
      val () = checkInt "a & b has 1 true row" (1, trueRows (parse "a & b"))
      val () = checkInt "a | b has 3 true rows" (3, trueRows (parse "a | b"))
      val () = checkInt "a -> b has 3 true rows" (3, trueRows (parse "a -> b"))
      val () = checkInt "a <-> b has 2 true rows" (2, trueRows (parse "a <-> b"))
      (* first row is all-false, last row all-true *)
      val tt = truthTable (parse "a & b")
      val () = check "first row all false"
                 (#1 (hd tt) = [("a", false), ("b", false)])
      val () = check "last row all true"
                 (#1 (List.last tt) = [("a", true), ("b", true)])
      val () = check "rows count up in binary"
                 (List.map (List.map #2 o #1) (truthTable (parse "a & b & c"))
                  = List.tabulate (8, fn r => [r div 4 = 1, r div 2 mod 2 = 1, r mod 2 = 1]))
      val () = check "no variables: one row" (truthTable TrueP = [([], true)])

      val () = section "decision procedures"
      val () = checkBool "a -> a tautology"     (true,  isTautology (parse "a -> a"))
      val () = checkBool "a | !a tautology"      (true,  isTautology (parse "a | !a"))
      val () = checkBool "a & b not tautology"   (false, isTautology (parse "a & b"))
      val () = checkBool "a & !a contradiction"  (true,  isContradiction (parse "a & !a"))
      val () = checkBool "a satisfiable"         (true,  isSatisfiable (parse "a"))
      val () = checkBool "a & !a unsatisfiable"  (false, isSatisfiable (parse "a & !a"))
      val () = checkBool "Peirce's law tautology"
                 (true, isTautology (parse "((a -> b) -> a) -> a"))

      (* 40 variables: only possible by stopping at the first witness (2^40
         rows neither fit in memory nor in a 32-bit int) *)
      fun big opr = List.foldl opr (Var "y") (List.tabulate (39, fn i => Var ("x" ^ Int.toString i)))
      fun answers name (expected, f) =
        checkBool name (expected, f () handle Overflow => not expected)
      val () = answers "40-variable | satisfiable" (true, fn () => isSatisfiable (big Or))
      val () = answers "40-variable | not contradiction" (false, fn () => isContradiction (big Or))
      val () = answers "40-variable & not tautology" (false, fn () => isTautology (big And))
      val () = answers "40-variable | and & not equiv" (false, fn () => equiv (big Or) (big And))

      val () = section "equiv"
      val () = check "De Morgan AND" (equiv (parse "!(a & b)") (parse "!a | !b"))
      val () = check "De Morgan OR"  (equiv (parse "!(a | b)") (parse "!a & !b"))
      val () = check "imp as or"     (equiv (parse "a -> b") (parse "!a | b"))
      val () = check "iff expansion"
                 (equiv (parse "a <-> b") (parse "(a -> b) & (b -> a)"))
      val () = checkBool "a not equiv b" (false, equiv (parse "a") (parse "b"))

      val () = section "NNF"
      val () = check "NNF of !(a & b)"
                 (toNNF (parse "!(a & b)") = Or (Not (Var "a"), Not (Var "b")))
      val () = check "NNF of !!a = a" (toNNF (parse "!!a") = Var "a")
      val nnfForms = ["!(a & b) -> c", "a <-> (b | !c)", "!(a -> b)"]
      val () = check "NNF preserves truth tables"
                 (List.all (fn s => equiv (parse s) (toNNF (parse s))) nnfForms)

      val () = section "CNF"
      val cnfForms = ["a | (b & c)", "(a & b) | (c & d)", "a <-> b", "!(a -> b) | c"]
      val () = check "CNF preserves truth tables"
                 (List.all (fn s => equiv (parse s) (toCNF (parse s))) cnfForms)
      val () = check "CNF result is in CNF shape"
                 (List.all (fn s => isCNF (toCNF (parse s))) cnfForms)

      (* n variables chained with <-> need 2^(n-1) clauses *)
      fun clauses (And (a, b)) = clauses a + clauses b
        | clauses _ = 1
      val chain4 = parse "a <-> b <-> c <-> d"
      val () = checkString "CNF of a <-> b" ("(!a | b) & (a | !b)", pretty (toCNF (parse "a <-> b")))
      val () = checkInt "CNF of a 4-variable <-> chain" (8, clauses (toCNF chain4))
      val () = checkInt "CNF of its negation" (8, clauses (toCNF (Not chain4)))
      val () = check "those CNFs preserve truth tables"
                 (equiv chain4 (toCNF chain4) andalso equiv (Not chain4) (toCNF (Not chain4))
                  andalso isCNF (toCNF chain4) andalso isCNF (toCNF (Not chain4)))

      val () = section "DNF"
      val dnfForms = ["a & (b | c)", "(a | b) & (c | d)", "a <-> b", "!(a & b) & c"]
      val () = check "DNF preserves truth tables"
                 (List.all (fn s => equiv (parse s) (toDNF (parse s))) dnfForms)

      (* the exhaustive small-scope suite and the newer functions *)
      val () = MoreTests.run ()
    in
      Harness.run ()
    end

  val run = runAll
end
