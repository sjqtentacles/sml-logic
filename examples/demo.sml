(* demo.sml - parse a formula, print its truth table, classify it, and show the
   normal forms; then the other spellings and printing styles, models,
   simplification, clause sets, definitional CNF and truth tables as data.  Deterministic: identical output on every run and both
   compilers. *)

structure L = Logic

fun bit b = if b then "1" else "0"

fun showRow (assign, v) =
  "    " ^ String.concatWith " " (List.map (fn (_, b) => bit b) assign)
  ^ "  |  " ^ bit v

val () = print "Formula: a & b | !c -> d\n"
val p = L.parse "a & b | !c -> d"
val () = print ("  pretty : " ^ L.pretty p ^ "\n")
val () = print ("  vars   : [" ^ String.concatWith ", " (L.vars p) ^ "]\n")

val () = print "\nTruth table of  a -> b  (header a b | a->b):\n"
val () = List.app (fn r => print (showRow r ^ "\n")) (L.truthTable (L.parse "a -> b"))

val () = print "\nClassification:\n"
fun classify s =
  let val q = L.parse s
  in print ("  " ^ s ^ "  ->  "
            ^ (if L.isTautology q then "tautology"
               else if L.isContradiction q then "contradiction"
               else "contingent") ^ "\n")
  end
val () = classify "a -> a"
val () = classify "a & !a"
val () = classify "a -> b"

val () = print "\nNormal forms of  a <-> b :\n"
val ab = L.parse "a <-> b"
val () = print ("  NNF : " ^ L.pretty (L.toNNF ab) ^ "\n")
val () = print ("  CNF : " ^ L.pretty (L.toCNF ab) ^ "\n")
val () = print ("  DNF : " ^ L.pretty (L.toDNF ab) ^ "\n")

val () = print "\nDe Morgan check:  !(a & b)  ===  !a | !b  ->  "
val () = print (Bool.toString (L.equiv (L.parse "!(a & b)") (L.parse "!a | !b")) ^ "\n")

(* ---- the rest of the toolkit ------------------------------------------ *)

val () = print "\nTruth table as text:\n"
val () = print (L.truthTableString (L.parse "a ^ b -> c"))

val () = print "\nOther spellings and styles:\n"
val q = L.parse "a <- b ^ c"
val () = print ("  a <- b ^ c  reads as  " ^ L.pretty q ^ "\n")
val () = print ("  Unicode : " ^ L.prettyWith {style = L.Unicode} q ^ "\n")
val () = print ("  LaTeX   : " ^ L.prettyWith {style = L.Latex} q ^ "\n")
val () =
  case L.parseResult "a & (b | )" of
    L.Ok _ => print "  parsed\n"
  | L.Error {pos, msg} =>
      print ("  a & (b | )  fails at offset " ^ Int.toString pos ^ ": " ^ msg ^ "\n")

fun showRowOpt NONE = "none"
  | showRowOpt (SOME row) =
      String.concatWith ", " (List.map (fn (n, v) => n ^ "=" ^ bit v) row)

val () = print "\nModels:\n"
val mp = L.parse "(a -> b) & (b -> c) & !c"
val () = print ("  formula        : " ^ L.pretty mp ^ "\n")
val () = print ("  first model    : " ^ showRowOpt (L.findModel mp) ^ "\n")
val () = print ("  model count    : " ^ Int.toString (L.countModels mp) ^ "\n")
val () = print ("  counterexample : " ^ showRowOpt (L.counterexample mp) ^ "\n")
val () = print ("  entails !a     : " ^ Bool.toString (L.entails [mp] (L.parse "!a")) ^ "\n")

val () = print "\nSimplify and cofactors:\n"
val sp = L.parse "(a & 1 -> b | 0) & (c | !c)"
val () = print ("  " ^ L.pretty sp ^ "  =>  " ^ L.pretty (L.simplify sp) ^ "\n")
val mux = L.parse "s & x | !s & y"
val () = print ("  " ^ L.pretty mux ^ "  with s=1: " ^ L.pretty (L.cofactor ("s", true) mux)
                ^ ",  with s=0: " ^ L.pretty (L.cofactor ("s", false) mux) ^ "\n")

fun showLit (n, true) = n
  | showLit (n, false) = "!" ^ n
fun showSets sets =
  "[" ^ String.concatWith ", "
          (List.map (fn s => "[" ^ String.concatWith " " (List.map showLit s) ^ "]") sets)
  ^ "]"
(* Int.toString writes ~5; DIMACS wants -5 *)
fun showNum n = if n < 0 then "-" ^ Int.toString (~n) else Int.toString n
fun showNums cls =
  String.concatWith "  "
    (List.map (fn cl => String.concatWith " " (List.map showNum cl @ ["0"])) cls)

val () = print "\nClause sets of  (a | b) & (a | !b) & (c -> a) :\n"
val cp = L.parse "(a | b) & (a | !b) & (c -> a)"
val () = print ("  toCNF      : " ^ L.pretty (L.toCNF cp) ^ "\n")
val () = print ("  cnfClauses : " ^ showSets (L.cnfClauses cp) ^ "\n")
val () = print ("  dnfTerms   : " ^ showSets (L.dnfTerms cp) ^ "\n")

val () = print "\nDefinitional CNF of  a <-> b <-> c <-> d  (clauses end in 0, as in DIMACS):\n"
val chain = L.parse "a <-> b <-> c <-> d"
val (ts, names) = L.tseitin chain
val (pg, _) = L.tseitinPG chain
val () = print ("  variables 1.." ^ Int.toString (List.length names) ^ " are "
                ^ String.concatWith " " names ^ "\n")
val () = print ("  by distribution    : " ^ Int.toString (List.length (L.cnfClauses chain)) ^ " clauses\n")
val () = print ("  tseitin            : " ^ Int.toString (List.length ts) ^ " clauses\n")
val () = print ("  tseitinPG          : " ^ Int.toString (List.length pg) ^ " clauses\n")
val () = print ("  tseitinPG clauses  : " ^ showNums pg ^ "\n")

val () = print "\nFrom a truth table (majority of three):\n"
val maj = L.fromTruthTable ["a", "b", "c"]
            [false, false, false, true, false, true, true, true]
val () = print ("  canonical DNF : " ^ L.pretty maj ^ "\n")
val () = print ("  minterms      : "
                ^ String.concatWith " " (List.map Int.toString (L.minterms maj)) ^ "\n")
val () = print ("  via its CNF   : " ^ showSets (L.dnfTerms (L.toCanonicalCNF maj)) ^ "\n")

(* a full adder built from gates against its arithmetic specification *)
val () = print "\nFull adder, gates against specification:\n"
val sum   = L.parse "(a ^ b) ^ cin"
val carry = L.parse "a & b | cin & (a ^ b)"
val sumSpec   = L.fromTruthTable ["a", "b", "cin"]
                  [false, true, true, false, true, false, false, true]
val carrySpec = L.fromTruthTable ["a", "b", "cin"]
                  [false, false, false, true, false, true, true, true]
val () = print ("  sum   matches : " ^ Bool.toString (L.equiv sum sumSpec) ^ "\n")
val () = print ("  carry matches : " ^ Bool.toString (L.equiv carry carrySpec) ^ "\n")
val () = print ("  carry = majority(a, b, cin) : "
                ^ Bool.toString (L.equiv carry (L.parse "a & b | a & cin | b & cin")) ^ "\n")
