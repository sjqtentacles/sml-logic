(* demo.sml - parse a formula, print its truth table, classify it, and show the
   normal forms.  Deterministic: identical output on every run and both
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
