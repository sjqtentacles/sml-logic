(* More tests for sml-logic: the exhaustive small-scope suite and the checks
   for positions, extra spellings, printing styles, models, structure,
   simplification, clause sets, definitional CNF and canonical forms.

   No randomness in the earlier sections.  `small` below is every formula of depth at most 2 over the
   atoms a, b, 1, 0: 4 of depth 0, 72 up to depth 1, 20,812 up to depth 2.
   Each property is checked on all of them and reported as one line; a
   failing line names the first formula it fails on.

   Expected strings and clause lists were worked out by hand from the
   definitions in logic.sig.  The per-connective clauses of the definitional
   CNF are the standard ones for d <-> (x op y). *)

structure MoreTests =
struct
  open Harness
  structure L = Logic

  val a = L.Var "a"
  val b = L.Var "b"
  val c = L.Var "c"

  val atoms = [a, b, L.TrueP, L.FalseP]

  fun grow prev =
    let
      fun bin mk =
        List.concat (List.map (fn x => List.map (fn y => mk (x, y)) prev) prev)
    in
      atoms @ List.map L.Not prev
      @ bin L.And @ bin L.Or @ bin L.Imp @ bin L.Iff
    end

  val depth1 = grow atoms
  val small = grow depth1

  (* one line per property; exceptions count as failures *)
  fun forAll name pred xs =
    case List.find (fn p => not (pred p handle _ => false)) xs of
      NONE => check name true
    | SOME p => check (name ^ " [fails on " ^ L.pretty p ^ "]") false

  fun hasConst L.TrueP = true
    | hasConst L.FalseP = true
    | hasConst (L.Var _) = false
    | hasConst (L.Not x) = hasConst x
    | hasConst (L.And (x, y)) = hasConst x orelse hasConst y
    | hasConst (L.Or (x, y)) = hasConst x orelse hasConst y
    | hasConst (L.Imp (x, y)) = hasConst x orelse hasConst y
    | hasConst (L.Iff (x, y)) = hasConst x orelse hasConst y

  (* constant-free unless the whole formula is a constant *)
  fun constFree L.TrueP = true
    | constFree L.FalseP = true
    | constFree p = not (hasConst p)

  (* the message `parse` raises, or "" *)
  fun parseMsg s = (ignore (L.parse s); "") handle L.Parse m => m

  fun errorAt s =
    case L.parseResult s of
      L.Ok _ => (~1, "")
    | L.Error {pos, msg} => (pos, msg)

  fun checkError name (s, pos, msg) =
    check name (errorAt s = (pos, msg) andalso parseMsg s = msg)

  (* ---- invariants of a cleaned literal-list set ---- *)
  fun strictlySorted ((x, _) :: (rest as (y, _) :: _)) =
        String.compare (x, y) = LESS andalso strictlySorted rest
    | strictlySorted (_ : L.literal list) = true
  fun subset (xs : L.literal list, ys) =
    List.all (fn x => List.exists (fn y => y = x) ys) xs
  fun noSubsumed sets =
    let
      fun go (_, []) = true
        | go (seen, s :: rest) =
            not (List.exists (fn t => subset (t, s)) (seen @ rest))
            andalso go (s :: seen, rest)
    in go ([], sets) end
  fun shortestFirst (x :: (rest as y :: _)) =
        List.length x <= List.length y andalso shortestFirst rest
    | shortestFirst (_ : L.literal list list) = true
  fun clean sets =
    List.all strictlySorted sets andalso noSubsumed sets andalso shortestFirst sets

  (* ---- brute force over numbered clauses ---- *)
  fun pow2 0 = 1 | pow2 n = 2 * pow2 (n - 1)
  fun bitOf (mask, i) = (mask div pow2 i) mod 2 = 1
  fun litHolds mask l = if l > 0 then bitOf (mask, l - 1) else not (bitOf (mask, ~l - 1))
  fun holds mask cls = List.all (List.exists (litHolds mask)) cls
  fun maxVar cls =
    List.foldl (fn (cl, m) => List.foldl (fn (l, m) => Int.max (abs l, m)) m cl) 0 cls

  (* which assignments of variables 1..n (as bit masks) extend to a
     satisfying assignment of the clauses *)
  fun projections (cls, n) =
    let
      val total = Int.max (maxVar cls, n)
      val sat = List.filter (fn m => holds m cls) (List.tabulate (pow2 total, fn m => m))
    in List.tabulate (pow2 n, fn m => List.exists (fn s => s mod pow2 n = m) sat) end

  (* the models of p as the same kind of list: variable i is bit i-1 *)
  fun modelMask p =
    let
      val names = L.vars p
      fun pos (s, i, x :: xs) = if x = s then i else pos (s, i + 1, xs)
        | pos (_, _, []) = raise Fail "unknown name"
    in
      List.tabulate (pow2 (List.length names),
                     fn m => L.eval (fn s => bitOf (m, pos (s, 0, names))) p)
    end

  fun connectives (L.Not x) = connectives x
    | connectives (L.And (x, y)) = 1 + connectives x + connectives y
    | connectives (L.Or (x, y)) = 1 + connectives x + connectives y
    | connectives (L.Imp (x, y)) = 1 + connectives x + connectives y
    | connectives (L.Iff (x, y)) = 1 + connectives x + connectives y
    | connectives _ = 0
  fun iffs (L.Not x) = iffs x
    | iffs (L.And (x, y)) = iffs x + iffs y
    | iffs (L.Or (x, y)) = iffs x + iffs y
    | iffs (L.Imp (x, y)) = iffs x + iffs y
    | iffs (L.Iff (x, y)) = 1 + iffs x + iffs y
    | iffs _ = 0

  fun tseitinOk f p =
    let val (cls, names) = f p
    in names = L.vars p
       andalso projections (cls, List.length names) = modelMask p
    end

  fun tseitinSmall f p =
    let
      val (cls, _) = f p
      val q = L.simplify p
    in
      List.length cls <= 3 * connectives q + iffs q + 1
      andalso List.all (fn cl => List.length cl <= 3) cls
    end

  fun earlier () =
    let
      open L

      (* ------------------------------------------------------------ *)
      val () = section "small scope: generator"
      val () = checkInt "formulas up to depth 1" (72, List.length depth1)
      val () = checkInt "formulas up to depth 2" (20812, List.length small)

      val () = section "small scope: printing round trips"
      val () = forAll "parse (pretty p) = p" (fn p => parse (pretty p) = p) small
      val () = forAll "parse (prettyWith Unicode p) = p"
                 (fn p => parse (prettyWith {style = Unicode} p) = p) small
      val () = forAll "prettyWith Ascii = pretty"
                 (fn p => prettyWith {style = Ascii} p = pretty p) small
      val () = forAll "parseResult agrees with parse"
                 (fn p => parseResult (pretty p) = Ok p) depth1

      val () = section "small scope: normal forms"
      val () = forAll "toNNF preserves the truth table" (fn p => equiv p (toNNF p)) small
      val () = forAll "toNNF result is an NNF" (isNNF o toNNF) small
      val () = forAll "toCNF preserves the truth table" (fn p => equiv p (toCNF p)) small
      val () = forAll "toCNF result is a CNF" (isCNF o toCNF) small
      val () = forAll "toDNF preserves the truth table" (fn p => equiv p (toDNF p)) small
      val () = forAll "toDNF result is a DNF" (isDNF o toDNF) small
      val () = forAll "a CNF or DNF is an NNF"
                 (fn p => (not (isCNF p) orelse isNNF p)
                          andalso (not (isDNF p) orelse isNNF p)) small

      val () = section "small scope: simplify"
      val () = forAll "simplify preserves the truth table" (fn p => equiv p (simplify p)) small
      val () = forAll "simplify is idempotent"
                 (fn p => let val q = simplify p in simplify q = q end) small
      val () = forAll "simplify leaves no inner constant" (constFree o simplify) small
      val () = forAll "simplify never grows" (fn p => size (simplify p) <= size p) small
      val () = forAll "simplify adds no variable"
                 (fn p => List.all (fn v => List.exists (fn w => w = v) (vars p))
                            (vars (simplify p))) small
      val () = forAll "toCNF o simplify is a constant-free CNF"
                 (fn p => let val q = toCNF (simplify p)
                          in constFree q andalso isCNF q andalso equiv p q end) small
      val () = forAll "toDNF o simplify is a constant-free DNF"
                 (fn p => let val q = toDNF (simplify p)
                          in constFree q andalso isDNF q andalso equiv p q end) small

      val () = section "small scope: models"
      fun trueRows p = List.filter (fn (_, v) => v) (truthTable p)
      val () = forAll "countModels = true rows of truthTable"
                 (fn p => countModels p = List.length (trueRows p)) small
      val () = forAll "models = true rows of truthTable"
                 (fn p => models p = List.map #1 (trueRows p)) small
      val () = forAll "findModel is the first model"
                 (fn p => findModel p = (case models p of [] => NONE | m :: _ => SOME m)) small
      val () = forAll "findModel agrees with isSatisfiable"
                 (fn p => isSome (findModel p) = isSatisfiable p) small
      val () = forAll "counterexample falsifies, and exists unless a tautology"
                 (fn p => case counterexample p of
                            NONE => isTautology p
                          | SOME row => not (eval (envOfList row) p)
                                        andalso not (isTautology p)) small
      val () = forAll "counterexample p = findModel (Not p)"
                 (fn p => counterexample p = findModel (Not p)) small
      val () = forAll "entails [p] q for q = toCNF p, and [] only for tautologies"
                 (fn p => entails [p] (toCNF p) andalso entails [] p = isTautology p) small
      val () = forAll "minterms and maxterms split the rows"
                 (fn p =>
                    let
                      val values = List.map #2 (truthTable p)
                      val n = List.length values
                      fun pick want =
                        List.filter (fn i => List.nth (values, i) = want)
                          (List.tabulate (n, fn i => i))
                    in minterms p = pick true andalso maxterms p = pick false end) small

      val () = section "small scope: canonical forms"
      val () = forAll "toCanonicalDNF is an equivalent DNF"
                 (fn p => let val q = toCanonicalDNF p in isDNF q andalso equiv p q end) small
      val () = forAll "toCanonicalCNF is an equivalent CNF"
                 (fn p => let val q = toCanonicalCNF p in isCNF q andalso equiv p q end) small
      val () = forAll "fromTruthTable inverts truthTable"
                 (fn p => equiv p (fromTruthTable (vars p) (List.map #2 (truthTable p)))) small
      val () = forAll "fromTruthTable (vars p) = toCanonicalDNF p"
                 (fn p => fromTruthTable (vars p) (List.map #2 (truthTable p))
                          = toCanonicalDNF p) small

      val () = section "small scope: clause sets"
      val () = forAll "cnfClauses is equivalent"
                 (fn p => equiv p (fromClauses (cnfClauses p))) small
      val () = forAll "cnfClauses is sorted, merged and subsumption-free"
                 (clean o cnfClauses) small
      val () = forAll "dnfTerms is equivalent"
                 (fn p => equiv p (fromTerms (dnfTerms p))) small
      val () = forAll "dnfTerms is sorted, merged and subsumption-free"
                 (clean o dnfTerms) small
      val () = forAll "fromClauses gives a constant-free CNF"
                 (fn p => let val q = fromClauses (cnfClauses p)
                          in isCNF q andalso constFree q end) small
      val () = forAll "fromTerms gives a constant-free DNF"
                 (fn p => let val q = fromTerms (dnfTerms p)
                          in isDNF q andalso constFree q end) small
      val () = forAll "numbered keeps shape and names"
                 (fn p =>
                    let
                      val cls = cnfClauses p
                      val (nums, names) = numbered cls
                      fun back l = (List.nth (names, abs l - 1), l > 0)
                    in List.map (List.map back) nums = cls end) small

      val () = section "small scope: definitional CNF"
      val () = forAll "tseitin: models of the clauses project onto models of p"
                 (tseitinOk tseitin) small
      val () = forAll "tseitinPG: models of the clauses project onto models of p"
                 (tseitinOk tseitinPG) small
      val () = forAll "tseitin: at most 3 clauses a connective, 4 for <->"
                 (tseitinSmall tseitin) small
      val () = forAll "tseitinPG: never more clauses than tseitin"
                 (fn p => List.length (#1 (tseitinPG p)) <= List.length (#1 (tseitin p))
                          andalso tseitinSmall tseitinPG p) small
      val () = forAll "numbered cnfClauses has the same models as p"
                 (fn p =>
                    (* only when no variable was simplified away *)
                    let val (nums, names) = numbered (cnfClauses p)
                    in names <> vars p
                       orelse projections (nums, List.length names) = modelMask p
                    end) small

      val () = section "small scope: structure"
      val () = forAll "compare (p, p) = EQUAL" (fn p => compare (p, p) = EQUAL) small
      val () = check "compare is EQUAL exactly on equal formulas, and antisymmetric"
                 (List.all
                    (fn p =>
                       List.all
                         (fn q =>
                            let val pq = compare (p, q) val qp = compare (q, p)
                            in (pq = EQUAL) = (p = q)
                               andalso (case pq of
                                          LESS => qp = GREATER
                                        | GREATER => qp = LESS
                                        | EQUAL => qp = EQUAL)
                            end) depth1) depth1)
      fun increasing (x :: (rest as y :: _)) =
            compare (x, y) = LESS andalso increasing rest
        | increasing _ = true
      val () = forAll "subformulas is strictly increasing and holds p"
                 (fn p => let val subs = subformulas p
                          in increasing subs andalso List.exists (fn q => q = p) subs
                             andalso List.length subs <= size p end) small
      val () = forAll "every subformula's subformulas are subformulas"
                 (fn p =>
                    let val subs = subformulas p
                    in List.all (fn q => List.all (fn r => List.exists (fn s => s = r) subs)
                                           (subformulas q)) subs
                    end) depth1
      val () = forAll "size and depth bounds"
                 (fn p => depth p <= 2 andalso depth p < size p andalso size p <= 7) small
      val identity = {var = Var, neg = Not, conj = And, disj = Or, imp = Imp,
                      iff = Iff, top = TrueP, bot = FalseP}
      val () = forAll "fold with the constructors is the identity"
                 (fn p => fold identity p = p) small
      val () = forAll "subst with NONE is the identity"
                 (fn p => subst (fn _ => NONE) p = p) small
      val () = forAll "rename then rename back"
                 (fn p => rename (fn s => String.extract (s, 1, NONE))
                            (rename (fn s => "x" ^ s) p) = p) small
      val negVars = subst (fn s => SOME (Not (Var s)))
      val () = forAll "dual p is !p with every variable negated"
                 (fn p => equiv (dual p) (Not (negVars p))) small
      val () = forAll "dual (dual p) is equivalent to p"
                 (fn p => equiv (dual (dual p)) p) small
      val () = forAll "Shannon expansion over cofactors"
                 (fn p =>
                    let val hi = cofactor ("a", true) p val lo = cofactor ("a", false) p
                    in equiv p (Or (And (a, hi), And (Not a, lo)))
                       andalso not (List.exists (fn v => v = "a") (vars hi @ vars lo))
                       andalso constFree hi andalso constFree lo
                    end) small

      (* ------------------------------------------------------------ *)
      val () = section "truth table: order and edge cases"
      val () = check "all four rows of a -> b, in order"
                 (truthTable (parse "a -> b")
                  = [([("a", false), ("b", false)], true),
                     ([("a", false), ("b", true)], true),
                     ([("a", true), ("b", false)], false),
                     ([("a", true), ("b", true)], true)])
      val () = check "rows follow sorted names, not order of appearance"
                 (truthTable (parse "b & !a")
                  = [([("a", false), ("b", false)], false),
                     ([("a", false), ("b", true)], true),
                     ([("a", true), ("b", false)], false),
                     ([("a", true), ("b", true)], false)])
      val () = check "zero-variable table of 1 -> 0" (truthTable (parse "1 -> 0") = [([], false)])
      val () = check "equiv across different variable sets: a & (b | !b) and a"
                 (equiv (parse "a & (b | !b)") a)
      val () = check "equiv across different variable sets: a | b & !b and a"
                 (equiv (parse "a | b & !b") a andalso equiv a (parse "a | b & !b"))
      val () = checkBool "a and a & b are not equivalent" (false, equiv a (parse "a & b"))
      val () = checkBool "disjoint variables: a and b" (false, equiv a b)
      val () = check "disjoint variables: a | !a and b | !b" (equiv (parse "a | !a") (parse "b | !b"))

      val () = section "parse: spellings"
      val () = check "<=> is <->" (parse "a <=> b" = Iff (a, b))
      val () = check "<=> is right associative" (parse "a <=> b <=> c" = Iff (a, Iff (b, c)))
      val () = check "^ is the negated biconditional" (parse "a ^ b" = Not (Iff (a, b)))
      val () = check "^ is left associative"
                 (parse "a ^ b ^ c" = Not (Iff (Not (Iff (a, b)), c)))
      val () = check "^ binds tighter than | and looser than &"
                 (parse "a | b ^ c & a" = Or (a, Not (Iff (b, And (c, a)))))
      val () = check "a ^ b is true on exactly the two mixed rows"
                 (List.map #2 (truthTable (parse "a ^ b")) = [false, true, true, false])
      val () = check "<- is implication reversed" (parse "a <- b" = Imp (b, a))
      val () = check "<- without spaces" (parse "a<-b" = Imp (b, a))
      val () = check "<-> still wins over <-" (parse "a<->b" = Iff (a, b))
      val () = check "<- is right associative" (parse "a <- b <- c" = Imp (Imp (c, b), a))
      val () = check "<- sits at the level of ->"
                 (parse "a | b <- c & a <-> b" = Iff (Imp (And (c, a), Or (a, b)), b))
      val () = check "-> then <-" (parse "a -> b <- c" = Imp (a, Imp (c, b)))
      (* UTF-8: not, and, or, implies, iff, top, bottom *)
      val uNot = "\194\172" val uAnd = "\226\136\167" val uOr = "\226\136\168"
      val uImp = "\226\134\146" val uIff = "\226\134\148"
      val uTop = "\226\138\164" val uBot = "\226\138\165"
      val () = check "UTF-8 not / and / or / implies"
                 (parse (uNot ^ "a " ^ uAnd ^ " b " ^ uOr ^ " c " ^ uImp ^ " a")
                  = parse "!a & b | c -> a")
      val () = check "UTF-8 iff, top and bottom"
                 (parse ("a " ^ uIff ^ " " ^ uTop ^ " " ^ uAnd ^ " " ^ uBot)
                  = Iff (a, And (TrueP, FalseP)))
      val () = check "UTF-8 double arrows"
                 (parse "a \226\135\146 b \226\135\148 c" = parse "a -> b <-> c")
      val () = check "UTF-8 reverse arrow and xor"
                 (parse "a \226\134\144 b \226\138\149 c" = parse "a <- b ^ c")
      val () = check "UTF-8 symbols need no spaces"
                 (parse ("a" ^ uAnd ^ uNot ^ "b") = And (a, Not b))
      val () = check "symbols inside a quoted name are part of the name"
                 (parse ("\"" ^ uAnd ^ "^<-\"") = Var (uAnd ^ "^<-"))
      val () = check "xor is still a variable name" (parse "xor & a" = And (Var "xor", a))

      val () = section "parse: errors carry a position"
      val () = checkError "dangling &" ("a &", 3, "unexpected end of input")
      val () = checkError "empty input" ("", 0, "unexpected end of input")
      val () = checkError "blank input" ("   ", 3, "unexpected end of input")
      val () = checkError "unbalanced (" ("(a", 2, "expected ')'")
      val () = checkError "wrong closer" ("(a b)", 3, "expected ')'")
      val () = checkError "trailing tokens" ("a b", 2, "trailing tokens")
      val () = checkError "stray )" ("a & b)", 5, "trailing tokens")
      val () = checkError "operator where an atom belongs" ("a & | b", 4, "expected an atom")
      val () = checkError "lone )" (")", 0, "expected an atom")
      val () = checkError "bad operator -<" ("a -< b", 2, "expected '>' after '-'")
      val () = checkError "bad operator =" ("a = b", 2, "expected '>' after '='")
      val () = checkError "bad operator <=" ("ab <= b", 3, "expected '<->' or '<=>'")
      val () = checkError "bad operator <" ("a < b", 2, "expected '<->' or '<=>'")
      val () = checkError "unexpected character" ("a & $", 4, "unexpected character: $")
      val () = checkError "digit other than 0 and 1" ("a | 2", 4, "unexpected character: 2")
      val () = checkError "unterminated quoted name" ("a & \"ab", 4, "unterminated quoted name")
      val () = checkError "quoted name ending in backslash" ("\"ab\\", 0, "unterminated quoted name")
      val () = checkError "unknown escape" ("\"a\\nb\"", 2, "bad escape in quoted name")
      val () = checkError "half a UTF-8 symbol" ("a \226\136 b", 2, "unexpected character: \226")
      val () = checkError "lexical errors come before syntax errors" ("a b $", 4, "unexpected character: $")
      val () = checkError "position counts tabs and newlines as one" ("a\n\t&\n)", 5, "expected an atom")
      val () = checkError "position after a two-byte symbol" (uNot ^ uNot ^ " )", 5, "expected an atom")
      val () = check "parseResult Ok" (parseResult "a -> b" = Ok (Imp (a, b)))
      val () = check "parse raises Parse and nothing else"
                 (List.all (fn s => (ignore (parse s); false) handle Parse _ => true | _ => false)
                    ["a &", "(a", "a b", "a -< b", "\"ab", "$", "a <", ")", ""])

      val () = section "validName"
      val () = check "identifiers" (List.all validName ["a", "_", "_x1", "Abc_9", "truer", "xor", "T"])
      val () = check "everything else"
                 (not (List.exists validName ["", "true", "false", "1", "1a", "p'", "a b", "a-b", uAnd]))
      val () = check "pretty quotes exactly the invalid names"
                 (List.all (fn s => (pretty (Var s) = s) = validName s)
                    ["a", "_x1", "true", "false", "", "p'", "a b", "xor"])

      val () = section "pretty: parenthesisation matrix"
      val matrix =
        [("b & c & a", And (And (b, c), a)),
         ("a & (b & c)", And (a, And (b, c))),
         ("(b | c) & a", And (Or (b, c), a)),
         ("a & (b | c)", And (a, Or (b, c))),
         ("(b -> c) & a", And (Imp (b, c), a)),
         ("a & (b -> c)", And (a, Imp (b, c))),
         ("(b <-> c) & a", And (Iff (b, c), a)),
         ("a & (b <-> c)", And (a, Iff (b, c))),
         ("b & c | a", Or (And (b, c), a)),
         ("a | b & c", Or (a, And (b, c))),
         ("b | c | a", Or (Or (b, c), a)),
         ("a | (b | c)", Or (a, Or (b, c))),
         ("(b -> c) | a", Or (Imp (b, c), a)),
         ("a | (b -> c)", Or (a, Imp (b, c))),
         ("(b <-> c) | a", Or (Iff (b, c), a)),
         ("a | (b <-> c)", Or (a, Iff (b, c))),
         ("b & c -> a", Imp (And (b, c), a)),
         ("a -> b & c", Imp (a, And (b, c))),
         ("b | c -> a", Imp (Or (b, c), a)),
         ("a -> b | c", Imp (a, Or (b, c))),
         ("(b -> c) -> a", Imp (Imp (b, c), a)),
         ("a -> b -> c", Imp (a, Imp (b, c))),
         ("(b <-> c) -> a", Imp (Iff (b, c), a)),
         ("a -> (b <-> c)", Imp (a, Iff (b, c))),
         ("b & c <-> a", Iff (And (b, c), a)),
         ("a <-> b & c", Iff (a, And (b, c))),
         ("b | c <-> a", Iff (Or (b, c), a)),
         ("a <-> b | c", Iff (a, Or (b, c))),
         ("b -> c <-> a", Iff (Imp (b, c), a)),
         ("a <-> b -> c", Iff (a, Imp (b, c))),
         ("(b <-> c) <-> a", Iff (Iff (b, c), a)),
         ("a <-> b <-> c", Iff (a, Iff (b, c))),
         ("!(b & c)", Not (And (b, c))),
         ("!(b | c)", Not (Or (b, c))),
         ("!(b -> c)", Not (Imp (b, c))),
         ("!(b <-> c)", Not (Iff (b, c))),
         ("!!a", Not (Not a)),
         ("!a & !b", And (Not a, Not b)),
         ("!1 | !0", Or (Not TrueP, Not FalseP))]
      val () = List.app (fn (s, p) => checkString ("pretty " ^ s) (s, pretty p)) matrix
      val () = check "every matrix entry parses back to its formula"
                 (List.all (fn (s, p) => parse s = p) matrix)

      val () = section "prettyWith"
      val sample = parse "a & b | !c -> (a <-> 1 & 0)"
      val () = checkString "Ascii" ("a & b | !c -> (a <-> 1 & 0)", prettyWith {style = Ascii} sample)
      val () = checkString "Unicode"
                 ("a " ^ uAnd ^ " b " ^ uOr ^ " " ^ uNot ^ "c " ^ uImp ^ " (a " ^ uIff
                  ^ " " ^ uTop ^ " " ^ uAnd ^ " " ^ uBot ^ ")",
                  prettyWith {style = Unicode} sample)
      val () = checkString "Latex"
                 ("a \\land b \\lor \\lnot c \\to (a \\leftrightarrow \\top \\land \\bot)",
                  prettyWith {style = Latex} sample)
      val () = checkString "Latex negated group"
                 ("\\lnot (a \\land b)", prettyWith {style = Latex} (Not (And (a, b))))
      val () = checkString "Latex escapes _ in an identifier"
                 ("x\\_1 \\lor \\lnot \\_y", prettyWith {style = Latex} (parse "x_1 | !_y"))
      val () = checkString "Latex puts other names in \\text"
                 ("\\text{p'} \\land \\text{50\\% \\{a\\_b\\}}",
                  prettyWith {style = Latex} (And (Var "p'", Var "50% {a_b}")))
      val () = checkString "Latex backslash, tilde and caret in a name"
                 ("\\text{\\textbackslash{}\\textasciitilde{}\\textasciicircum{}}",
                  prettyWith {style = Latex} (Var "\\~^"))
      val () = checkString "Unicode quotes odd names like pretty"
                 (uNot ^ "\"true\"", prettyWith {style = Unicode} (Not (Var "true")))
      val () = check "odd names round-trip through Unicode"
                 (List.all (fn s => parse (prettyWith {style = Unicode} (Not (Var s))) = Not (Var s))
                    ["true", "p'", "", "a b", "\"", "\\", uAnd])

      val () = section "truthTableString"
      val () = checkString "a -> b"
                 ("a b | a -> b\n\
                  \----+-------\n\
                  \0 0 | 1\n\
                  \0 1 | 1\n\
                  \1 0 | 0\n\
                  \1 1 | 1\n",
                  truthTableString (parse "a -> b"))
      val () = checkString "columns as wide as their names"
                 ("b foo | foo & !b\n\
                  \------+---------\n\
                  \0 0   | 0\n\
                  \0 1   | 1\n\
                  \1 0   | 0\n\
                  \1 1   | 0\n",
                  truthTableString (parse "foo & !b"))
      val () = checkString "no variables" ("1 -> 0\n------\n0\n", truthTableString (parse "1 -> 0"))
      val () = checkString "quoted name in the header"
                 ("\"p'\" | !\"p'\"\n-----+------\n0    | 1\n1    | 0\n",
                  truthTableString (Not (Var "p'")))
      val () = checkInt "8 rows, a header and a rule for three variables"
                 (10, List.length (String.fields (fn ch => ch = #"\n")
                                     (truthTableString (parse "a & b & c"))) - 1)

      (* ------------------------------------------------------------ *)
      val () = section "models"
      val () = check "findModel a & !b"
                 (findModel (parse "a & !b") = SOME [("a", true), ("b", false)])
      val () = check "findModel takes the first row: a | b"
                 (findModel (parse "a | b") = SOME [("a", false), ("b", true)])
      val () = check "findModel of a contradiction" (findModel (parse "a & !a") = NONE)
      val () = check "findModel without variables"
                 (findModel TrueP = SOME [] andalso findModel FalseP = NONE)
      val () = check "counterexample a -> b"
                 (counterexample (parse "a -> b") = SOME [("a", true), ("b", false)])
      val () = check "counterexample of a tautology"
                 (counterexample (parse "((a -> b) -> a) -> a") = NONE)
      val () = check "models a | b"
                 (models (parse "a | b")
                  = [[("a", false), ("b", true)], [("a", true), ("b", false)],
                     [("a", true), ("b", true)]])
      val () = check "models of a contradiction" (models (parse "a & !a") = [])
      val () = checkInt "countModels a | b" (3, countModels (parse "a | b"))
      val () = checkInt "countModels a <-> b <-> c" (4, countModels (parse "a <-> b <-> c"))
      val () = checkInt "countModels of 1" (1, countModels TrueP)
      fun xs n = List.tabulate (n, fn i => Var ("x" ^ Int.toString i))
      fun disj n = List.foldl (fn (v, acc) => Or (acc, v)) (Var "y") (xs n)
      fun conj n = List.foldl (fn (v, acc) => And (acc, v)) (Var "y") (xs n)
      val () = checkInt "countModels of a 12-variable disjunction" (4095, countModels (disj 11))
      val () = checkInt "countModels of a 12-variable conjunction" (1, countModels (conj 11))
      (* 40 variables: found without walking 2^40 rows *)
      val () = check "findModel of a 40-variable disjunction sets only the last name"
                 (case findModel (disj 39) of
                    SOME row => List.map #1 row = vars (disj 39)
                                andalso List.filter #2 row = [("y", true)]
                  | NONE => false)
      val () = check "counterexample of a 40-variable conjunction is all false"
                 (case counterexample (conj 39) of
                    SOME row => List.length row = 40 andalso not (List.exists #2 row)
                  | NONE => false)
      val () = check "modus ponens" (entails [a, parse "a -> b"] b)
      val () = checkBool "a -> b alone does not give b" (false, entails [parse "a -> b"] b)
      val () = check "hypothetical syllogism"
                 (entails [parse "a -> b", parse "b -> c"] (parse "a -> c"))
      val () = check "inconsistent premises entail anything" (entails [a, Not a] b)
      val () = check "no premises: tautologies only"
                 (entails [] (parse "a | !a") andalso not (entails [] a))
      val () = checkBool "affirming the consequent" (false, entails [parse "a -> b", b] a)
      val () = checkBool "a refuted entailment over 40 variables stops at the refuting row"
                 (false, entails [disj 39] (conj 39))
      val env = envOfList [("a", true), ("b", false), ("a", false)]
      val () = check "envOfList: first binding wins, unlisted is false"
                 (env "a" andalso not (env "b") andalso not (env "zzz"))

      (* ------------------------------------------------------------ *)
      val () = section "structure"
      val f1 = parse "a & b | !c"
      val () = checkInt "size" (6, size f1)
      val () = checkInt "depth" (2, depth f1)
      val () = checkInt "size of an atom" (1, size TrueP)
      val () = checkInt "depth of an atom" (0, depth a)
      val () = checkInt "depth of !!!a" (3, depth (parse "!!!a"))
      val () = check "subformulas in compare order"
                 (subformulas f1 = [a, b, c, Not c, And (a, b), f1])
      val () = check "subformulas are distinct" (subformulas (parse "a & a") = [a, And (a, a)])
      val () = check "subformulas of an atom" (subformulas FalseP = [FalseP])
      val () = check "compare: constructor order"
                 (List.all (fn (x, y) => compare (x, y) = LESS andalso compare (y, x) = GREATER)
                    [(FalseP, TrueP), (TrueP, a), (a, Not a), (Not b, And (a, a)),
                     (And (b, b), Or (a, a)), (Or (b, b), Imp (a, a)), (Imp (b, b), Iff (a, a))])
      val () = check "compare: variables by name, then left to right"
                 (compare (a, b) = LESS andalso compare (Var "B", a) = LESS
                  andalso compare (And (a, b), And (a, c)) = LESS
                  andalso compare (And (b, a), And (a, c)) = GREATER
                  andalso compare (Not (Not a), Not (Not a)) = EQUAL)
      val () = checkInt "fold counts variable occurrences"
                 (3, fold {var = fn _ => 1, neg = fn n => n, conj = op +, disj = op +,
                           imp = op +, iff = op +, top = 0, bot = 0} (parse "a & b | !a -> 1"))
      val () = checkString "fold can print prefix form"
                 ("or(and(a,b),not(c))",
                  fold {var = fn s => s, neg = fn s => "not(" ^ s ^ ")",
                        conj = fn (x, y) => "and(" ^ x ^ "," ^ y ^ ")",
                        disj = fn (x, y) => "or(" ^ x ^ "," ^ y ^ ")",
                        imp = fn (x, y) => "imp(" ^ x ^ "," ^ y ^ ")",
                        iff = fn (x, y) => "iff(" ^ x ^ "," ^ y ^ ")",
                        top = "1", bot = "0"} f1)
      val () = check "subst is simultaneous"
                 (subst (fn "a" => SOME b | "b" => SOME a | _ => NONE) (parse "a -> b & c")
                  = parse "b -> a & c")
      val () = check "subst a formula for a variable"
                 (subst (fn "a" => SOME (parse "b & c") | _ => NONE) (parse "a -> !a")
                  = parse "b & c -> !(b & c)")
      val () = check "rename"
                 (rename (String.map Char.toUpper) (parse "a & b | !c") = parse "A & B | !C")
      val () = check "rename may merge variables"
                 (vars (rename (fn _ => "z") (parse "a & b | !c")) = ["z"])
      val () = check "dual of a & (b | 0)" (dual (parse "a & (b | 0)") = parse "a | b & 1")
      val () = check "dual of a -> b" (dual (parse "a -> b") = And (Not a, b))
      val () = check "dual of a <-> b" (dual (parse "a <-> b") = Not (Iff (a, b)))
      val () = check "dual keeps negation" (dual (parse "!(a & b)") = parse "!(a | b)")
      val mux = parse "a & b | !a & c"
      val () = check "cofactor picks the branch"
                 (cofactor ("a", true) mux = b andalso cofactor ("a", false) mux = c)
      val () = check "cofactor on an absent variable only simplifies"
                 (cofactor ("z", true) mux = mux andalso cofactor ("z", true) (parse "a & 1") = a)

      val () = section "simplify"
      fun simp (input, expected) =
        checkString ("simplify " ^ input) (expected, pretty (simplify (parse input)))
      val () = List.app simp
        [("a & 1", "a"), ("1 & a", "a"), ("a & 0", "0"), ("0 & a", "0"),
         ("a | 1", "1"), ("1 | a", "1"), ("a | 0", "a"), ("0 | a", "a"),
         ("a -> 1", "1"), ("1 -> a", "a"), ("a -> 0", "!a"), ("0 -> a", "1"),
         ("a <-> 1", "a"), ("1 <-> a", "a"), ("a <-> 0", "!a"), ("0 <-> a", "!a"),
         ("!1", "0"), ("!0", "1"), ("!!a", "a"), ("!!!a", "!a"),
         ("a & a", "a"), ("a | a", "a"), ("a -> a", "1"), ("a <-> a", "1"),
         ("a & !a", "0"), ("!a & a", "0"), ("a | !a", "1"), ("!a | a", "1"),
         ("a -> !a", "!a"), ("!a -> a", "a"), ("a <-> !a", "0"), ("!a <-> a", "0"),
         ("!a -> 0", "a"), ("!a <-> 0", "a"),
         ("(a | b) <-> (a | b)", "1"), ("(a & b) & !(a & b)", "0"),
         ("a | !a | b", "1"), ("(a & 1) -> (b | 0)", "a -> b"),
         ("!(a & 0) & b", "b"), ("a & b", "a & b"), ("a & b | b & a", "a & b | b & a"),
         ("(a -> 0) -> 0", "a"), ("((a <-> 1) | 0) & (1 -> b)", "a & b")]
      val () = check "toCNF alone keeps the constant, with simplify it is folded"
                 (toCNF (Or (a, TrueP)) = Or (a, TrueP)
                  andalso toCNF (simplify (Or (a, TrueP))) = TrueP)

      val () = section "shape predicates"
      val () = check "isLiteral" (isLiteral a andalso isLiteral (Not a)
                                  andalso not (isLiteral TrueP)
                                  andalso not (isLiteral (Not (Not a)))
                                  andalso not (isLiteral (And (a, b))))
      val () = check "isNNF accepts" (List.all (isNNF o parse)
                                        ["a", "!a", "a & (b | !c)", "1 | a", "(a | b) & (a | (b & c))"])
      val () = check "isNNF rejects" (not (List.exists (isNNF o parse)
                                             ["!!a", "!(a & b)", "a -> b", "a <-> b", "a & !1"]))
      val () = check "isCNF accepts" (List.all (isCNF o parse)
                                        ["a", "!a | b", "(a | b) & (!a | c)", "a & b & c",
                                         "(a | (b | c)) & (a & b)", "1"])
      val () = check "isCNF rejects" (not (List.exists (isCNF o parse)
                                             ["a | b & c", "a -> b", "!(a | b)", "(a & b | c) & a"]))
      val () = check "isDNF accepts" (List.all (isDNF o parse)
                                        ["a", "a & !b", "a & b | !a & c", "a | b | c", "0"])
      val () = check "isDNF rejects" (not (List.exists (isDNF o parse)
                                             ["a & (b | c)", "a <-> b", "!(a & b)", "(a | b) & c | a"]))

      (* ------------------------------------------------------------ *)
      val () = section "clause sets"
      val () = check "cnfClauses a <-> b"
                 (cnfClauses (parse "a <-> b")
                  = [[("a", false), ("b", true)], [("a", true), ("b", false)]])
      val () = check "dnfTerms a <-> b"
                 (dnfTerms (parse "a <-> b")
                  = [[("a", false), ("b", false)], [("a", true), ("b", true)]])
      val () = check "a subsumed clause is removed" (cnfClauses (parse "(a | b) & a") = [[("a", true)]])
      val () = check "an absorbed term is removed" (dnfTerms (parse "a & b | a") = [[("a", true)]])
      val () = check "repeated literals merge" (cnfClauses (parse "b | a | b | a") = [[("a", true), ("b", true)]])
      val () = check "tautological clause dropped" (cnfClauses (parse "(a | !a | b) & c") = [[("c", true)]])
      val () = check "contradictory term dropped" (dnfTerms (parse "a & !a & b | c") = [[("c", true)]])
      val () = check "shortest first, then by literal"
                 (cnfClauses (parse "(b | c) & (a | c) & !c")
                  = [[("c", false)], [("a", true), ("c", true)], [("b", true), ("c", true)]])
      val () = check "constants: clauses"
                 (cnfClauses TrueP = [] andalso cnfClauses FalseP = [[]]
                  andalso cnfClauses (parse "a | 1") = [] andalso cnfClauses (parse "a & 0") = [[]]
                  andalso cnfClauses (parse "a | 0") = [[("a", true)]])
      val () = check "constants: terms"
                 (dnfTerms TrueP = [[]] andalso dnfTerms FalseP = []
                  andalso dnfTerms (parse "a | 1") = [[]] andalso dnfTerms (parse "a & 0") = []
                  andalso dnfTerms (parse "a & 1") = [[("a", true)]])
      val () = check "a | !a has no clauses; a & !a has no terms"
                 (cnfClauses (parse "a | !a") = [] andalso dnfTerms (parse "a & !a") = [])
      val () = check "distribution: (a & b) | (c & d)"
                 (cnfClauses (parse "(a & b) | (c & d)")
                  = [[("a", true), ("c", true)], [("a", true), ("d", true)],
                     [("b", true), ("c", true)], [("b", true), ("d", true)]])
      fun iffChain n = List.foldr Iff (Var "y") (xs n)
      val () = checkInt "5-variable <-> chain: 16 clauses" (16, List.length (cnfClauses (iffChain 4)))
      val () = check "those clauses are equivalent to the chain"
                 (equiv (iffChain 4) (fromClauses (cnfClauses (iffChain 4))))
      val () = checkInt "5-variable <-> chain: 16 terms" (16, List.length (dnfTerms (iffChain 4)))
      val () = checkInt "consensus collapses: (a | b) & (a | !b) & (!a | b) & (!a | !b) has 0 terms"
                 (0, List.length (dnfTerms (parse "(a | b) & (a | !b) & (!a | b) & (!a | !b)")))
      val () = check "fromClauses"
                 (fromClauses [[("a", true), ("b", false)], [("c", true)]] = parse "(a | !b) & c")
      val () = check "fromClauses edge cases"
                 (fromClauses [] = TrueP andalso fromClauses [[]] = FalseP
                  andalso fromClauses [[("a", false)]] = Not a
                  andalso fromClauses [[("a", true)], [], [("b", true)]] = And (And (a, FalseP), b))
      val () = check "fromTerms"
                 (fromTerms [[("a", true), ("b", false)], [("c", true)]] = parse "a & !b | c")
      val () = check "fromTerms edge cases"
                 (fromTerms [] = FalseP andalso fromTerms [[]] = TrueP
                  andalso fromTerms [[("a", true), ("b", true), ("c", true)]] = parse "a & b & c")
      val () = check "numbered a <-> b"
                 (numbered (cnfClauses (parse "a <-> b")) = ([[~1, 2], [1, ~2]], ["a", "b"]))
      val () = check "numbered sorts names and keeps clause order"
                 (numbered [[("z", true)], [("m", false), ("a", true)], [("z", false), ("m", true)]]
                  = ([[3], [~2, 1], [~3, 2]], ["a", "m", "z"]))
      val () = check "numbered edge cases"
                 (numbered [] = ([], []) andalso numbered [[]] = ([[]], []))

      val () = section "definitional CNF"
      val () = check "tseitin a & b"
                 (tseitin (parse "a & b") = ([[~3, 1], [~3, 2], [3, ~1, ~2], [3]], ["a", "b"]))
      val () = check "tseitinPG a & b"
                 (tseitinPG (parse "a & b") = ([[~3, 1], [~3, 2], [3]], ["a", "b"]))
      val () = check "tseitin a | b"
                 (tseitin (parse "a | b") = ([[~3, 1, 2], [3, ~1], [3, ~2], [3]], ["a", "b"]))
      val () = check "tseitin a -> b"
                 (tseitin (parse "a -> b") = ([[~3, ~1, 2], [3, 1], [3, ~2], [3]], ["a", "b"]))
      val () = check "tseitin a <-> b"
                 (tseitin (parse "a <-> b")
                  = ([[~3, ~1, 2], [~3, 1, ~2], [3, 1, 2], [3, ~1, ~2], [3]], ["a", "b"]))
      val () = check "tseitinPG a <-> b keeps only d -> (a <-> b)"
                 (tseitinPG (parse "a <-> b") = ([[~3, ~1, 2], [~3, 1, ~2], [3]], ["a", "b"]))
      val () = check "negation flips the polarity and needs no variable"
                 (tseitinPG (parse "!(a & b)") = ([[3, ~1, ~2], [~3]], ["a", "b"]))
      val () = check "literals" (tseitin a = ([[1]], ["a"]) andalso tseitin (Not a) = ([[~1]], ["a"]))
      val () = check "nested: definitions innermost first, names before fresh variables"
                 (tseitinPG (parse "z & (a | b)")
                  = ([[~4, 1, 2], [~5, 3], [~5, 4], [5]], ["a", "b", "z"]))
      val () = check "tautology found by simplify" (tseitin (parse "a | !a") = ([], ["a"]))
      val () = check "contradiction found by simplify" (tseitin (parse "a & !a") = ([[]], ["a"]))
      val () = check "a simplified-away variable keeps its number"
                 (tseitin (parse "a & 1 | b & 0 | c") = ([[~4, 1, 3], [4, ~1], [4, ~3], [4]], ["a", "b", "c"]))
      (* linear where toCNF is exponential: 2^29 clauses by distribution *)
      val chain30 = iffChain 29
      val () = checkInt "30-variable <-> chain: 4 clauses a connective plus one"
                 (4 * 29 + 1, List.length (#1 (tseitin chain30)))
      val () = checkInt "30-variable <-> chain: 29 fresh variables" (59, maxVar (#1 (tseitin chain30)))
      val () = checkInt "tseitinPG on the chain: only the outermost <-> is halved"
                 (4 * 28 + 2 + 1, List.length (#1 (tseitinPG chain30)))
      val deep = List.foldl (fn (v, acc) => Imp (v, Or (Not v, And (acc, v)))) (Var "y") (xs 200)
      val () = checkInt "a 600-connective formula: 3 clauses a connective plus one"
                 (3 * 600 + 1, List.length (#1 (tseitin deep)))
      val () = check "tseitinPG on it is strictly smaller"
                 (List.length (#1 (tseitinPG deep)) < 3 * 600 + 1)
      val three = [parse "(a <-> b) -> (c & !a)", parse "!(a -> (b <-> !c)) | (b & !c)",
                   parse "(a | b) & (!a | c) & (!b | !c) & (a <-> c)",
                   parse "!((a & b -> c) <-> (a -> b -> c))",
                   parse "((a <-> b) <-> c) <-> (a <-> (b <-> c))"]
      val () = check "three-variable formulas: tseitin projects onto the models"
                 (List.all (tseitinOk tseitin) three)
      val () = check "three-variable formulas: tseitinPG projects onto the models"
                 (List.all (tseitinOk tseitinPG) three)

      (* ------------------------------------------------------------ *)
      val () = section "truth tables as data"
      val () = checkIntList "minterms a & b" ([3], minterms (parse "a & b"))
      val () = checkIntList "maxterms a & b" ([0, 1, 2], maxterms (parse "a & b"))
      val () = checkIntList "minterms a -> b" ([0, 1, 3], minterms (parse "a -> b"))
      val () = checkIntList "minterms a <-> b <-> c" ([1, 2, 4, 7], minterms (parse "a <-> b <-> c"))
      val () = checkIntList "minterms of 1" ([0], minterms TrueP)
      val () = checkIntList "maxterms of 1" ([], maxterms TrueP)
      val () = checkString "toCanonicalDNF a -> b"
                 ("!a & !b | !a & b | a & b", pretty (toCanonicalDNF (parse "a -> b")))
      val () = checkString "toCanonicalCNF a -> b" ("!a | b", pretty (toCanonicalCNF (parse "a -> b")))
      val () = checkString "toCanonicalCNF a <-> b"
                 ("(a | !b) & (!a | b)", pretty (toCanonicalCNF (parse "a <-> b")))
      val () = check "canonical forms of constants and tautologies"
                 (toCanonicalDNF TrueP = TrueP andalso toCanonicalDNF FalseP = FalseP
                  andalso toCanonicalCNF TrueP = TrueP andalso toCanonicalCNF FalseP = FalseP
                  andalso toCanonicalCNF (parse "a | !a") = TrueP
                  andalso toCanonicalDNF (parse "a & !a") = FalseP)
      val () = check "fromTruthTable: xor column"
                 (fromTruthTable ["a", "b"] [false, true, true, false]
                  = Or (And (Not a, b), And (a, Not b)))
      val () = check "fromTruthTable keeps the given name order"
                 (fromTruthTable ["b", "a"] [false, true, false, false] = And (Not b, a))
      val () = check "fromTruthTable without names"
                 (fromTruthTable [] [true] = TrueP andalso fromTruthTable [] [false] = FalseP)
      val () = check "fromTruthTable all false" (fromTruthTable ["a"] [false, false] = FalseP)
      val () = check "fromTruthTable majority of three"
                 (equiv (fromTruthTable ["a", "b", "c"]
                           [false, false, false, true, false, true, true, true])
                    (parse "a & b | a & c | b & c"))
      fun raisesTable f = (ignore (f ()); false) handle Table _ => true | _ => false
      val () = check "Table: too few values" (raisesTable (fn () => fromTruthTable ["a", "b"] [true, false, true]))
      val () = check "Table: too many values" (raisesTable (fn () => fromTruthTable ["a"] [true, false, true]))
      val () = check "Table: no values" (raisesTable (fn () => fromTruthTable [] []))
      val () = check "Table: duplicate name" (raisesTable (fn () => fromTruthTable ["a", "a"] [true, false, true, false]))
      val () = check "Table: 40 names and 2 values fails at once"
                 (raisesTable (fn () => fromTruthTable (List.map (fn i => "x" ^ Int.toString i)
                                                          (List.tabulate (40, fn i => i)))
                                          [true, false]))
    in
      ()
    end

  (* ================================================================ *)
  (* Tests added after review.

     The "scale" sections have no timer (the library has no clock, and the
     output must be the same on both compilers): they run inputs large
     enough that the suite takes minutes instead of a second if a quadratic
     or cubic pass comes back.  Each also pins the exact result.

     The pseudo-random inputs come from a 16-bit linear congruential
     generator with a fixed seed, so they are the same on every run. *)

  fun pad6 i = StringCvt.padLeft #"0" 6 (Int.toString i)
  fun nv pre i = L.Var (pre ^ pad6 i)
  fun leftNest opr (x :: xs) = List.foldl (fn (y, acc) => opr (acc, y)) x xs
    | leftNest _ [] = raise Fail "leftNest"
  fun rightNest opr xs =
    case List.rev xs of
      x :: r => List.foldl (fn (y, acc) => opr (y, acc)) x r
    | [] => raise Fail "rightNest"

  fun lcg seed = (seed * 25173 + 13849) mod 65536

  (* the definition `vars` had before: insertion into a sorted list *)
  fun varsByInsertion p =
    let
      fun ins (x, []) = [x]
        | ins (x, y :: ys) =
            (case String.compare (x, y) of
               LESS => x :: y :: ys
             | EQUAL => y :: ys
             | GREATER => y :: ins (x, ys))
      fun go (L.Var s, acc) = ins (s, acc)
        | go (L.Not x, acc) = go (x, acc)
        | go (L.And (x, y), acc) = go (y, go (x, acc))
        | go (L.Or (x, y), acc) = go (y, go (x, acc))
        | go (L.Imp (x, y), acc) = go (y, go (x, acc))
        | go (L.Iff (x, y), acc) = go (y, go (x, acc))
        | go (_, acc) = acc
    in go (p, []) end

  (* insertion sort without duplicates, by a three-way comparison *)
  fun sortedBy cmp xs =
    let
      fun ins (x, []) = [x]
        | ins (x, y :: ys) =
            (case cmp (x, y) of
               LESS => x :: y :: ys
             | EQUAL => y :: ys
             | GREATER => y :: ins (x, ys))
    in List.foldl ins [] xs end

  fun litCmp ((x, p) : L.literal, (y, q) : L.literal) =
    case String.compare (x, y) of
      EQUAL => if p = q then EQUAL else if q then LESS else GREATER
    | ord => ord
  fun listCmp ([], []) = EQUAL
    | listCmp ([], _ :: _) = LESS
    | listCmp (_ :: _, []) = GREATER
    | listCmp (x :: xs, y :: ys) =
        (case litCmp (x, y) of EQUAL => listCmp (xs, ys) | ord => ord)
  fun setCmp (c, d) =
    case Int.compare (List.length c, List.length d) of
      EQUAL => listCmp (c, d)
    | ord => ord

  (* what `cnfClauses` must give for a conjunction of these clauses (and
     `dnfTerms` for a disjunction of these terms), straight from the
     contract in logic.sig and with no cleverness *)
  fun reduceNaive lists =
    let
      val sorted = List.map (sortedBy litCmp) lists
      fun twoSigns ((x, _) :: (rest as (y, _) :: _)) = x = y orelse twoSigns rest
        | twoSigns _ = false
      val sound = List.filter (not o twoSigns) sorted
      val distinct = sortedBy setCmp sound
    in
      List.filter
        (fn c => not (List.exists (fn d => d <> c andalso subset (d, c)) distinct))
        distinct
    end

  fun litOf (s, true) = L.Var s
    | litOf (s, false) = L.Not (L.Var s)

  (* `count` literal lists of 2 to 5 literals over 12 names *)
  fun randomLists (seed, count) =
    let
      fun lits (0, s, acc) = (acc, s)
        | lits (k, s, acc) =
            let val s1 = lcg s val s2 = lcg s1
            in lits (k - 1, s2,
                     ("v" ^ pad6 ((s1 div 16) mod 12), (s2 div 16) mod 2 = 0) :: acc)
            end
      fun go (0, _, acc) = acc
        | go (n, s, acc) =
            let val s1 = lcg s
                val (l, s2) = lits (2 + (s1 div 16) mod 4, s1, [])
            in go (n - 1, s2, l :: acc) end
    in go (count, seed, []) end

  (* the subformulas by the obvious method: collect, sort with `compare` *)
  fun subformulasNaive p =
    let
      fun go (q, acc) =
        let val acc = q :: acc
        in case q of
             L.Not x => go (x, acc)
           | L.And (x, y) => go (y, go (x, acc))
           | L.Or (x, y) => go (y, go (x, acc))
           | L.Imp (x, y) => go (y, go (x, acc))
           | L.Iff (x, y) => go (y, go (x, acc))
           | _ => acc
        end
    in sortedBy L.compare (go (p, [])) end

  (* a formula of the given depth over five names and the constants *)
  fun randomProp (seed, depth) =
    let
      val s1 = lcg seed
      val pick = (s1 div 16) mod 10
      fun two mk =
        let val (x, s2) = randomProp (s1, depth - 1)
            val (y, s3) = randomProp (s2, depth - 1)
        in (mk (x, y), s3) end
    in
      if depth = 0 orelse pick = 0 then
        let val s2 = lcg s1
            val k = (s2 div 16) mod 7
        in ((if k = 5 then L.TrueP else if k = 6 then L.FalseP
             else L.Var (String.str (Char.chr (97 + k)))), s2)
        end
      else if pick <= 2 then
        let val (x, s2) = randomProp (s1, depth - 1) in (L.Not x, s2) end
      else if pick <= 4 then two L.And
      else if pick <= 6 then two L.Or
      else if pick = 7 then two L.Imp
      else two L.Iff
    end
  fun randomProps (seed, depth, count) =
    let
      fun go (0, _, acc) = List.rev acc
        | go (n, s, acc) =
            let val (p, s') = randomProp (s, depth) in go (n - 1, s', p :: acc) end
    in go (count, seed, []) end

  (* the clauses p_a | !q_b | r_((a+b) mod m) for 0 <= a < b < m, as
     formulas and as the literal lists `cnfClauses` gives for them *)
  fun triples m =
    List.concat
      (List.tabulate (m, fn i =>
         List.tabulate (m - i - 1, fn d =>
           let val j = i + 1 + d
           in (i, [("p" ^ pad6 i, true), ("q" ^ pad6 j, false),
                   ("r" ^ pad6 ((i + j) mod m), true)])
           end)))

  fun clauseSetScale () =
    let
      open L
      val () = section "review S1: clause sets at scale"
      (* 19,900 three-literal clauses and the five units p_0 .. p_4, which
         subsume the 985 clauses that hold one of them *)
      val m = 200
      val all = triples m
      val units = List.tabulate (5, fn i => [("p" ^ pad6 i, true)])
      val lists = List.map #2 all @ units
      val expected = units @ List.map #2 (List.filter (fn (i, _) => i >= 5) all)
      val disj = List.map (leftNest Or o List.map litOf) lists
      val conj = List.map (leftNest And o List.map litOf) lists
      val () = checkInt "the input has 19,905 clauses" (19905, List.length lists)
      val () = checkInt "18,920 of them survive" (18920, List.length expected)
      val () = check "cnfClauses of a left-nested conjunction of 19,905 clauses"
                 (cnfClauses (leftNest And disj) = expected)
      val () = check "cnfClauses of the right-nested conjunction"
                 (cnfClauses (rightNest And disj) = expected)
      val () = check "dnfTerms of a left-nested disjunction of 19,905 terms"
                 (dnfTerms (leftNest Or conj) = expected)
      val () = check "dnfTerms of the right-nested disjunction"
                 (dnfTerms (rightNest Or conj) = expected)
      val () = check "the same clauses in reverse order"
                 (cnfClauses (leftNest And (List.rev disj)) = expected)

      (* one clause of 200,000 literals *)
      val n = 200000
      val xs = List.tabulate (n, fn i => "x" ^ pad6 i)
      val wide = List.map (fn s => (s, true)) xs
      val () = check "one clause of 200,000 literals, left-nested"
                 (cnfClauses (leftNest Or (List.map Var xs)) = [wide])
      val () = check "one clause of 200,000 literals, right-nested, names descending"
                 (cnfClauses (rightNest Or (List.rev (List.map Var xs))) = [wide])
      val () = check "one term of 200,000 literals"
                 (dnfTerms (leftNest And (List.map Var xs)) = [wide])
      val () = check "a repeated literal in it is merged"
                 (cnfClauses (Or (leftNest Or (List.map Var xs), Var "x000007")) = [wide])
      val () = check "a complementary literal makes the clause a tautology"
                 (cnfClauses (Or (leftNest Or (List.map Var xs), Not (Var "x000007"))) = []
                  andalso dnfTerms (And (leftNest And (List.map Var xs), Not (Var "x000007"))) = [])
      val () = check "200,000 unit clauses"
                 (cnfClauses (leftNest And (List.map Var xs)) = List.map (fn l => [l]) wide)
      val () = check "200,001 unit clauses, x and !x among them: both stay"
                 (cnfClauses (And (leftNest And (List.map Var xs), Not (Var "x000007")))
                  = List.concat
                      (List.map (fn (s, b) => if s = "x000007" then [[(s, false)], [(s, true)]]
                                              else [[(s, b)]]) wide))
    in () end

  fun clauseSetReference () =
    let
      open L
      val () = section "review S1: clause sets against the definition"
      fun agree seed =
        let
          val lists = randomLists (seed, 400)
          val want = reduceNaive lists
          val disj = List.map (leftNest Or o List.map litOf) lists
          val disjR = List.map (rightNest Or o List.map litOf) lists
          val conj = List.map (rightNest And o List.map litOf) lists
        in
          cnfClauses (leftNest And disj) = want
          andalso cnfClauses (rightNest And disjR) = want
          andalso dnfTerms (leftNest Or conj) = want
          andalso clean want
        end
      val () = check "400 random clauses of 2 to 5 literals, seed 1" (agree 1)
      val () = check "400 random clauses of 2 to 5 literals, seed 2" (agree 2)
      val () = check "400 random clauses of 2 to 5 literals, seed 3" (agree 3)
      val () = checkInt "the reference keeps 57 of the first 400"
                 (57, List.length (reduceNaive (randomLists (1, 400))))
      (* formulas that need distribution: the result is clean, equivalent,
         and the same whichever way round the operands are nested *)
      val deep = randomProps (7, 5, 400)
      val () = forAll "random depth-5 formulas: cnfClauses is clean and equivalent"
                 (fn p => let val cls = cnfClauses p
                          in clean cls andalso equiv (fromClauses cls) p end) deep
      val () = forAll "random depth-5 formulas: dnfTerms is clean and equivalent"
                 (fn p => let val ts = dnfTerms p
                          in clean ts andalso equiv (fromTerms ts) p end) deep
      fun mirror (And (x, y)) = And (mirror y, mirror x)
        | mirror (Or (x, y)) = Or (mirror y, mirror x)
        | mirror (Iff (x, y)) = Iff (mirror y, mirror x)
        | mirror (Imp (x, y)) = Imp (mirror x, mirror y)
        | mirror (Not x) = Not (mirror x)
        | mirror q = q
      val () = forAll "random depth-5 formulas: operand order does not matter"
                 (fn p => cnfClauses (mirror p) = cnfClauses p
                          andalso dnfTerms (mirror p) = dnfTerms p) deep
      val () = check "the empty clause subsumes everything"
                 (cnfClauses (parse "(a | b) & 0 & c") = [[]]
                  andalso dnfTerms (parse "(a & b) | 1 | c") = [[]])
      val () = check "subsumption across lengths"
                 (cnfClauses (parse "(a | b | c) & (a | c) & (b | c | d) & c & (a | b)")
                  = [[("c", true)], [("a", true), ("b", true)]])
      val () = check "a literal list is only subsumed by a proper subset"
                 (cnfClauses (parse "(a | b) & (b | a) & (a | !b)")
                  = [[("a", true), ("b", false)], [("a", true), ("b", true)]])
    in () end

  fun varsScale () =
    let
      open L
      val () = section "review S2: vars and tseitin at scale"
      val n = 200000
      val names = List.tabulate (n, fn i => "x" ^ pad6 i)
      val ascending = leftNest Or (List.map Var names)
      val descending = leftNest Or (List.rev (List.map Var names))
      val () = check "vars of 200,000 names met in ascending order" (vars ascending = names)
      val () = check "vars of 200,000 names met in descending order" (vars descending = names)
      val (cls, ns) = tseitin ascending
      val () = check "tseitin of a 200,000-variable disjunction names them in order" (ns = names)
      val () = checkInt "and gives 3 clauses per connective and the unit"
                 (3 * (n - 1) + 1, List.length cls)
      val () = check "its first definition and its unit clause"
                 (List.take (cls, 3) = [[~(n + 1), 1, 2], [n + 1, ~1], [n + 1, ~2]]
                  andalso List.last cls = [2 * n - 1])
      val (pg, pgNames) = tseitinPG ascending
      val () = check "tseitinPG of the same: one clause per connective and the unit"
                 (List.length pg = n andalso pgNames = names
                  andalso hd pg = [~(n + 1), 1, 2])
      val () = checkInt "tseitin with the names descending" (3 * (n - 1) + 1, List.length (#1 (tseitin descending)))
      (* 300,000 occurrences of 1,000 names, in a scattered order *)
      val thousand = List.tabulate (1000, fn i => "y" ^ pad6 i)
      val scattered =
        rightNest And (List.tabulate (300000, fn i => nv "y" (((i mod 1000) * 619) mod 1000)))
      val () = check "vars of 300,000 occurrences of 1,000 names" (vars scattered = thousand)
      val (cls2, ns2) = tseitin scattered
      val () = check "tseitin of that conjunction"
                 (ns2 = thousand andalso List.length cls2 = 3 * 299999 + 1)
      val () = section "review S2: vars against its earlier definition"
      val () = forAll "vars is what insertion into a sorted list gave"
                 (fn p => vars p = varsByInsertion p) small
      val odd = ["b", "", "B", "a b", "\195\169", "a", "_", "x10", "x2", "x1", "true", "\"", "ab", "a"]
      val () = check "the same on names that sort in surprising ways"
                 (List.all (fn f => let val p = f (List.map Var odd) in vars p = varsByInsertion p end)
                    [leftNest And, rightNest Or, leftNest Iff o List.rev,
                     fn xs => Not (rightNest Imp (xs @ xs))])
      val () = checkStringList "and the order is String.compare's"
                 (["", "\"", "B", "_", "a", "a b", "ab", "b", "true", "x1", "x10", "x2", "\195\169"],
                  vars (leftNest And (List.map Var odd)))
      val () = forAll "random depth-5 formulas: vars agrees as well"
                 (fn p => vars p = varsByInsertion p) (randomProps (11, 5, 400))
    in () end

  fun subformulaScale () =
    let
      open L
      val () = section "review S3: subformulas at scale"
      val n = 100000
      fun name i = nv "z" ((i * 31) mod 50)
      val fifty = List.tabulate (50, fn i => nv "z" i)
      (* left-nested chain: the prefixes, shortest first, after the names *)
      val xs = List.tabulate (n, name)
      val prefixes = Vector.fromList
                       (List.rev (#2 (List.foldl (fn (y, (acc, out)) =>
                                                    let val q = And (acc, y) in (q, q :: out) end)
                                        (hd xs, []) (tl xs))))
      val left = Vector.sub (prefixes, n - 2)
      val subs = Vector.fromList (subformulas left)
      val () = checkInt "a left-nested chain of 100,000 has 100,049 subformulas"
                 (n - 1 + 50, Vector.length subs)
      val () = check "the 50 names come first, in order"
                 (List.tabulate (50, fn i => Vector.sub (subs, i)) = fifty)
      val () = check "then the prefixes, shortest first (every 2497th is checked)"
                 (List.all (fn k => Vector.sub (subs, 50 + k) = Vector.sub (prefixes, k))
                    (0 :: n - 2 :: List.tabulate (40, fn i => 1 + i * 2497)))
      (* right-nested chain: the suffixes, in the order of the name strings *)
      val right = rightNest And xs
      val rsubs = subformulas right
      val () = checkInt "a right-nested chain of 100,000 has 100,049 subformulas"
                 (n - 1 + 50, List.length rsubs)
      val rv = Vector.fromList rsubs
      val () = check "the names first" (List.take (rsubs, 50) = fifty)
      val () = check "in compare order (40 neighbouring pairs are checked)"
                 (List.all (fn k => compare (Vector.sub (rv, k), Vector.sub (rv, k + 1)) = LESS)
                    (List.tabulate (40, fn i => 50 + i * 2497)))
      (* two chains that differ only in their last name: same-size pairs
         whose comparison has to walk the whole chain *)
      val m = 50000
      val ys = List.tabulate (m - 1, name)
      val twin = Or (leftNest And (ys @ [Var "w"]), leftNest And (ys @ [Var "z999999"]))
      val tsubs = subformulas twin
      val () = checkInt "twin chains share all but their last nodes"
                 (50 + 1 + (m - 2) + 2 + 1 + 1, List.length tsubs)
      val () = check "the twin formula itself is the last subformula"
                 (List.last tsubs = twin)

      val () = section "review S3: subformulas against the definition"
      fun same p = subformulas p = subformulasNaive p
      val () = forAll "all small formulas" same small
      val () = forAll "random depth-5 formulas" same (randomProps (5, 5, 400))
      val () = forAll "random depth-8 formulas" same (randomProps (9, 8, 40))
      val short = List.tabulate (300, fn i => nv "z" ((i * 7) mod 3))
      val () = check "chains of 300 over three names, every nesting and connective"
                 (List.all same
                    [leftNest And short, rightNest And short, leftNest Iff short,
                     rightNest Imp short, leftNest Or (List.map Not short),
                     List.foldl (fn (_, acc) => Not acc) (Var "a") short,
                     Or (leftNest And short, leftNest And (short @ [Var "w"])),
                     Iff (rightNest Or short, rightNest Or short)])
      val () = check "a formula made of one repeated subformula"
                 (let val q = parse "a & b"
                  in subformulas (And (Or (q, q), Or (q, q)))
                     = [a, b, q, And (Or (q, q), Or (q, q)), Or (q, q)]
                  end)
    in () end

  fun mutants () =
    let
      open L
      val () = section "review S4: cases no earlier test pinned"
      val () = checkInt "depth takes the deeper side: a & !!!b" (4, depth (parse "a & !!!b"))
      val () = checkInt "depth takes the deeper side: !!!a & b" (4, depth (parse "!!!a & b"))
      val () = checkInt "depth of (a -> (b <-> !c)) | d" (4, depth (parse "(a -> (b <-> !c)) | d"))
      val () = checkInt "depth of an unbalanced chain" (5, depth (parse "a & b & c & d & e & f"))
      val () = checkError "position after a three-byte operator"
                 ("a \226\136\167 )", 6, "expected an atom")
      val () = check "position after each UTF-8 symbol"
                 (List.all (fn sym => errorAt ("a " ^ sym ^ " )")
                                      = (3 + String.size sym, "expected an atom"))
                    ["\226\136\167", "\226\136\168", "\226\138\149", "\226\134\146",
                     "\226\135\146", "\226\134\144", "\226\134\148", "\226\135\148"])
      val () = checkError "position after a three-byte constant"
                 ("\226\138\164 \226\138\165", 4, "trailing tokens")
      val () = checkError "position after a quoted name" ("\"a b\" )", 6, "trailing tokens")
      val () = checkError "position after a quoted name with escapes"
                 ("\"a\\\"b\\\\\" & )", 11, "expected an atom")
      val () = checkError "position of a quoted name itself" ("a \"b c\"", 2, "trailing tokens")
      val () = checkError "position after several multi-byte tokens"
                 ("\194\172\"\195\169\" \226\136\168 \226\138\165 $", 15, "unexpected character: $")
    in () end

  fun notes () =
    let
      open L
      val () = section "review notes"
      (* N1: only a tautology that `simplify` reduces gives no clauses *)
      val syllogism = parse "(a -> b) & (b -> c) -> (a -> c)"
      val () = check "tseitin of a tautology simplify cannot see is an ordinary translation"
                 (isTautology syllogism andalso simplify syllogism = syllogism
                  andalso List.length (#1 (tseitin syllogism)) = 16
                  andalso List.length (#1 (tseitinPG syllogism)) = 8)
      val () = check "tseitin of one it can see is []"
                 (tseitin (parse "a | !a") = ([], ["a"])
                  andalso tseitin (parse "a & !a") = ([[]], ["a"]))
      (* N2: the message for a stray < is the one earlier versions gave *)
      val () = checkError "stray < keeps its message" ("a < b", 2, "expected '<->' or '<=>'")
      val () = checkError "so does <= without >" ("a <= b", 2, "expected '<->' or '<=>'")
      val () = checkError "and < at the end" ("a <", 2, "expected '<->' or '<=>'")
      (* N4: columns are measured in code points *)
      val () = checkString "truthTableString with a two-byte letter in a name"
                 ("long_name \"\195\169\" | \"\195\169\" & long_name\n\
                  \--------------+----------------\n\
                  \0         0   | 0\n\
                  \0         1   | 0\n\
                  \1         0   | 0\n\
                  \1         1   | 1\n",
                  truthTableString (And (Var "\195\169", Var "long_name")))
      val () = checkString "with three- and four-byte characters and no variables beside them"
                 ("\"\226\136\167\240\159\153\130\" | !\"\226\136\167\240\159\153\130\"\n\
                  \-----+------\n\
                  \0    | 1\n\
                  \1    | 0\n",
                  truthTableString (Not (Var "\226\136\167\240\159\153\130")))
      (* N5: LaTeX *)
      val latex = prettyWith {style = Latex}
      val () = checkString "Latex shows the empty name" ("\\text{``''}", latex (Var ""))
      val () = checkString "Latex writes < > | as text commands"
                 ("\\text{a\\textless{}b\\textgreater{}c\\textbar{}d}", latex (Var "a<b>c|d"))
      val () = checkString "Latex leaves quotes, spaces and other bytes alone"
                 ("\\lnot \\text{say \"\195\169\" 2+2}", latex (Not (Var "say \"\195\169\" 2+2")))
      val () = checkString "Latex with every escaped character at once"
                 ("\\text{\\{\\}\\$\\&\\#\\_\\%\\textasciitilde{}\\textasciicircum{}\\textbackslash{}\\textless{}\\textgreater{}\\textbar{}}",
                  latex (Var "{}$&#_%~^\\<>|"))
      val () = checkString "Latex keeps a digit-first name out of math italics"
                 ("\\text{2x} \\land x2", latex (And (Var "2x", Var "x2")))
      val () = checkString "Latex quotes the reserved words like any odd name"
                 ("\\text{true} \\lor \\text{false}", latex (Or (Var "true", Var "false")))
    in () end

  (* a section that raises is reported as a failure, and the rest still run *)
  fun guarded name f =
    f () handle e => check (name ^ ": stopped by exception " ^ General.exnName e) false

  fun run () =
    (guarded "earlier sections" earlier;
     guarded "review S1 (scale)" clauseSetScale;
     guarded "review S1 (reference)" clauseSetReference;
     guarded "review S2" varsScale;
     guarded "review S3" subformulaScale;
     guarded "review S4" mutants;
     guarded "review notes" notes)
end
