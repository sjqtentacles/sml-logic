# sml-logic

[![CI](https://github.com/sjqtentacles/sml-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-logic/actions/workflows/ci.yml)

A **propositional-logic toolkit** in pure Standard ML: a concrete-syntax
parser and pretty-printer, truth tables, the tautology / satisfiability /
equivalence decision procedures, and the **NNF / CNF / DNF** normal-form
transforms. Around that core: models and counterexamples, entailment,
simplification, substitution and a total order on formulas, cleaned clause
sets and a linear-size definitional (Tseitin) CNF in DIMACS-style numbering,
formulas from truth tables, and ASCII / Unicode / LaTeX printing.

```sml
datatype prop = Var of string | Not of prop | And of prop * prop
              | Or of prop * prop | Imp of prop * prop | Iff of prop * prop
              | TrueP | FalseP
```

> **Dependency-free by design.** The parser is a small **hand-rolled
> recursive-descent parser** living inside the library — no external
> parser-combinator package is vendored. No FFI, threads, clock or randomness:
> the same inputs always produce the same outputs under **MLton** and
> **Poly/ML**.

## Concrete syntax

`parse` accepts the following operators, from **loosest** to **tightest**
binding:

| Operator              | Meaning          | Associativity     |
|-----------------------|------------------|-------------------|
| `<->`, `<=>`          | biconditional    | right             |
| `->`,  `=>`           | implication      | right             |
| `<-`                  | reverse implication: `a <- b` is `b -> a` | right (same level as `->`) |
| `\|`,  `\|\|`         | disjunction      | left              |
| `^`                   | exclusive or: `a ^ b` is `!(a <-> b)` | left |
| `&`,   `&&`           | conjunction      | left              |
| `!`,   `~`            | negation         | prefix (tightest) |
| `( ... )`             | grouping         |                   |
| `1` / `true`          | constant `TrueP` |                   |
| `0` / `false`         | constant `FalseP`|                   |

Variables are identifiers (a letter or `_`, then alphanumerics/`_`); a variable
with any other name, or named `true` or `false`, is written in double quotes
(`"p'"`), with `\"` and `\\` for a quote and a backslash. So
`a & b | !c -> d` parses as `((a & b) | (!c)) -> d`. `pretty` round-trips:
`parse (pretty p)` is logically equivalent to `p`.

`^` and `<-` are sugar: the datatype has no constructor for them, so
`pretty` prints what they stand for. The usual symbols are read in UTF-8 as
well: `¬ ∧ ∨ ⊕ → ⇒ ← ↔ ⇔ ⊤ ⊥`; `prettyWith {style = Unicode}` writes
`¬ ∧ ∨ → ↔ ⊤ ⊥`, so its output parses back. Names are case-sensitive, so `True`
and `xor` are ordinary variables.

`parseResult` returns `Error {pos, msg}` instead of raising, where `pos` is
the 0-based byte offset of the offending token. The messages are the ones
earlier versions raised; a `<` that starts none of `<->`, `<=>`, `<-` still
reports `expected '<->' or '<=>'`.

## API

```sml
structure Logic : sig
  datatype prop = Var of string | Not of prop | And of prop * prop
                | Or of prop * prop | Imp of prop * prop | Iff of prop * prop
                | TrueP | FalseP
  exception Parse of string

  val parse  : string -> prop
  val pretty : prop -> string
  val vars   : prop -> string list
  val eval   : (string -> bool) -> prop -> bool
  val truthTable : prop -> (((string * bool) list) * bool) list
  val isTautology     : prop -> bool
  val isContradiction : prop -> bool
  val isSatisfiable   : prop -> bool
  val equiv  : prop -> prop -> bool
  val toNNF  : prop -> prop
  val toCNF  : prop -> prop
  val toDNF  : prop -> prop

  (* parsing with positions, printing *)
  datatype 'a result = Ok of 'a | Error of {pos : int, msg : string}
  val parseResult : string -> prop result
  val validName   : string -> bool
  datatype style = Ascii | Unicode | Latex
  val prettyWith       : {style : style} -> prop -> string
  val truthTableString : prop -> string

  (* models *)
  val envOfList      : (string * bool) list -> string -> bool
  val findModel      : prop -> (string * bool) list option
  val counterexample : prop -> (string * bool) list option
  val models         : prop -> (string * bool) list list
  val countModels    : prop -> int
  val entails        : prop list -> prop -> bool

  (* structure *)
  val compare     : prop * prop -> order
  val size        : prop -> int
  val depth       : prop -> int
  val subformulas : prop -> prop list
  val fold : {var : string -> 'a, neg : 'a -> 'a, conj : 'a * 'a -> 'a,
              disj : 'a * 'a -> 'a, imp : 'a * 'a -> 'a, iff : 'a * 'a -> 'a,
              top : 'a, bot : 'a} -> prop -> 'a
  val subst    : (string -> prop option) -> prop -> prop
  val rename   : (string -> string) -> prop -> prop
  val dual     : prop -> prop
  val cofactor : string * bool -> prop -> prop
  val simplify : prop -> prop
  val isLiteral : prop -> bool
  val isNNF : prop -> bool
  val isCNF : prop -> bool
  val isDNF : prop -> bool

  (* clause sets and definitional CNF *)
  type literal = string * bool
  val cnfClauses  : prop -> literal list list
  val dnfTerms    : prop -> literal list list
  val fromClauses : literal list list -> prop
  val fromTerms   : literal list list -> prop
  val numbered    : literal list list -> int list list * string list
  val tseitin     : prop -> int list list * string list
  val tseitinPG   : prop -> int list list * string list

  (* truth tables as data *)
  exception Table of string
  val fromTruthTable : string list -> bool list -> prop
  val minterms       : prop -> int list
  val maxterms       : prop -> int list
  val toCanonicalDNF : prop -> prop
  val toCanonicalCNF : prop -> prop
end
```

Notes on the newer functions (`logic.sig` has the full contracts):

- **Models.** `findModel` and `counterexample` return the first truth-table
  row that makes the formula true or false, and stop there, as the yes/no
  procedures do; `models`, `countModels`, `minterms` and the canonical forms
  visit all 2^n rows. `entails ps q` holds when every assignment satisfying
  all of `ps` satisfies `q`.
- **`simplify`** is one bottom-up pass: constant folding, double negation, and
  `x op x` / `x op !x` on syntactically equal operands. Its result holds a
  constant only if it *is* `TrueP` or `FalseP`. `toCNF` and `toDNF` do not
  call it (their output is unchanged from earlier versions); write
  `toCNF (simplify p)` for a constant-free CNF.
- **Clause sets.** `cnfClauses` / `dnfTerms` give the normal form as lists of
  `(name, sign)` literals with repeated literals merged, tautological clauses
  (contradictory terms) dropped and subsumed ones removed. `numbered` turns
  them into the `int list list` form SAT solvers take (names numbered from 1
  in sorted order, negative numbers for negated literals). The worst case is
  exponential, as for `toCNF` / `toDNF`, but a formula that is already a
  conjunction of clauses (a disjunction of terms for `dnfTerms`), however it
  is nested, costs a sort: 20,000 three-literal clauses or one clause of
  200,000 literals take a fraction of a second.
- **`tseitin`** gives a CNF that is satisfiable exactly when the formula is,
  linear in its size: one fresh variable and at most 3 clauses per connective
  (4 for `<->`), produced in O(n log n) time whatever the number and order of
  the variable names. `tseitinPG` is the Plaisted-Greenbaum variant, which keeps
  only the implication direction each subformula's polarity needs. Restricted
  to the named variables, the satisfying assignments of either are exactly
  the models of the formula. A 30-variable `<->` chain is 117 clauses this
  way and 2^29 by distribution. The result is `[]` or `[[]]` only when
  `simplify` reduces the formula to a constant; any other tautology is
  translated like every other formula, so `[]` is not a validity test.
- **`compare`** is a total order consistent with `=`, so formulas can key a
  map or be sorted without going through `pretty`. `subformulas` lists the
  distinct subformulas in that order in O(n log^2 n), long chains included,
  and `vars` is one sort of the occurrences.
- **Printing.** `prettyWith {style = Latex}` is for math mode; a name that is
  not an identifier goes in `\text{...}`, which needs `amsmath`, with
  `\ { } $ & # _ % ~ ^ < > |` escaped and the empty name shown as a pair of
  quotes. `truthTableString` sizes each column by the code points of its
  name, so quoted non-ASCII names stay aligned.
- **`open Logic`.** The structure now exports `size`, `compare`, `fold`,
  `depth`, `models`, `subst` and `rename` and the constructors `Ok`, `Error`,
  `Ascii`, `Unicode`, `Latex`. After `open Logic`, `size` is
  `Logic.size : prop -> int` and shadows the top-level
  `size : string -> int`; write `String.size` for the latter, or use
  qualified names (`structure L = Logic`).

## Example

```sml
val true = Logic.isTautology (Logic.parse "a -> a")
val true = Logic.isContradiction (Logic.parse "a & !a")
val true = Logic.equiv (Logic.parse "!(a & b)") (Logic.parse "!a | !b")   (* De Morgan *)

val p = Logic.parse "a & b | !c -> d"
val "a & b | !c -> d" = Logic.pretty p

(* a counterexample, and an entailment *)
val SOME [("a", true), ("b", false)] = Logic.counterexample (Logic.parse "a -> b")
val true = Logic.entails [Logic.parse "a -> b", Logic.parse "b -> c"] (Logic.parse "a -> c")

(* clauses ready for a SAT solver *)
val ([[~1, 2], [1, ~2]], ["a", "b"]) =
  Logic.numbered (Logic.cnfClauses (Logic.parse "a <-> b"))
val ([[~3, 1], [~3, 2], [3]], ["a", "b"]) = Logic.tseitinPG (Logic.parse "a & b")

(* simplification and printing *)
val "a -> b" = Logic.pretty (Logic.simplify (Logic.parse "(a & 1 -> b | 0) & (c | !c)"))
val "\\lnot (a \\land b)" =
  Logic.prettyWith {style = Logic.Latex} (Logic.parse "!(a & b)")
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
Formula: a & b | !c -> d
  pretty : a & b | !c -> d
  vars   : [a, b, c, d]

Truth table of  a -> b  (header a b | a->b):
    0 0  |  1
    0 1  |  1
    1 0  |  0
    1 1  |  1

Classification:
  a -> a  ->  tautology
  a & !a  ->  contradiction
  a -> b  ->  contingent

Normal forms of  a <-> b :
  NNF : a & b | !a & !b
  CNF : (!a | b) & (a | !b)
  DNF : a & b | !a & !b

De Morgan check:  !(a & b)  ===  !a | !b  ->  true

Truth table as text:
a b c | !(a <-> b) -> c
------+----------------
0 0 0 | 1
0 0 1 | 1
0 1 0 | 0
0 1 1 | 1
1 0 0 | 0
1 0 1 | 1
1 1 0 | 1
1 1 1 | 1

Other spellings and styles:
  a <- b ^ c  reads as  !(b <-> c) -> a
  Unicode : ¬(b ↔ c) → a
  LaTeX   : \lnot (b \leftrightarrow c) \to a
  a & (b | )  fails at offset 9: expected an atom

Models:
  formula        : (a -> b) & (b -> c) & !c
  first model    : a=0, b=0, c=0
  model count    : 1
  counterexample : a=0, b=0, c=1
  entails !a     : true

Simplify and cofactors:
  (a & 1 -> b | 0) & (c | !c)  =>  a -> b
  s & x | !s & y  with s=1: x,  with s=0: y

Clause sets of  (a | b) & (a | !b) & (c -> a) :
  toCNF      : (a | b) & (a | !b) & (!c | a)
  cnfClauses : [[a !b], [a b], [a !c]]
  dnfTerms   : [[a]]

Definitional CNF of  a <-> b <-> c <-> d  (clauses end in 0, as in DIMACS):
  variables 1..4 are a b c d
  by distribution    : 8 clauses
  tseitin            : 13 clauses
  tseitinPG          : 11 clauses
  tseitinPG clauses  : -5 -3 4 0  -5 3 -4 0  5 3 4 0  5 -3 -4 0  -6 -2 5 0  -6 2 -5 0  6 2 5 0  6 -2 -5 0  -7 -1 6 0  -7 1 -6 0  7 0

From a truth table (majority of three):
  canonical DNF : !a & b & c | a & !b & c | a & b & !c | a & b & c
  minterms      : 3 5 6 7
  via its CNF   : [[a b], [a c], [b c]]

Full adder, gates against specification:
  sum   matches : true
  carry matches : true
  carry = majority(a, b, cin) : true
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-logic
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-logic/logic.mlb` from your own `.mlb`
(MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML).

## Layout

```
sml.pkg                                   smlpkg manifest
Makefile                                  MLton + Poly/ML targets
.github/workflows/ci.yml                  CI: MLton + Poly/ML
lib/github.com/sjqtentacles/sml-logic/
  logic.sig    LOGIC signature
  logic.sml    parser + pretty + truth tables + normal forms
  sources.mlb / logic.mlb
examples/
  demo.sml     parse, truth table, classify, normal forms, models, clauses
test/
  harness.sml / test.sml                  67 reference checks
  test_more.sml                           395 more: every small formula, scale, corners
  entry.sml / main.sml
tools/polybuild                           Poly/ML build wrapper
```

## Tests

67 deterministic checks: parser structure and operator precedence/associativity
(`! > & > | > -> > <->`, alternate spellings `~ && || => <=>`), parse errors,
pretty-printing with minimal parentheses and a `parse ∘ pretty ∘ parse`
round-trip, sorted/unique `vars`, `eval`, truth tables (row counts and the
all-false → all-true ordering), the decision procedures (`a -> a` tautology,
`a & !a` contradiction, Peirce's law), `equiv` (both De Morgan laws, `a -> b`
≡ `!a | b`, the `<->` expansion), and NNF/CNF/DNF — each cross-checked to
**preserve the truth table** via `equiv`, with a structural CNF-shape check.

A further 395 checks live in `test/test_more.sml`. About fifty of them are
properties run over **every formula of depth at most 2** on the atoms `a`,
`b`, `1`, `0` (20,812 formulas, no randomness): `parse (pretty p) = p`
structurally, in ASCII and Unicode; NNF / CNF / DNF equivalence and shape;
`simplify` equivalence, idempotence and constant-freeness; `findModel`,
`counterexample`, `models`, `countModels`, `minterms` against `truthTable`;
clause sets equivalent, sorted and subsumption-free; the models of the
`tseitin` and `tseitinPG` clauses, found by brute force, projecting exactly
onto the models of the formula; `compare` consistent with `=`; duality and
Shannon expansion. The rest are hand-worked cases: all four rows of a
two-variable table in order, every spelling, the position and message of each
parse error, the parenthesisation of each operator pair, the three printing
styles, `truthTableString` layouts, the clauses `tseitin` emits for each
connective, and the `Table` errors.

The last 74 checks in that file guard the costs and the corners. The "scale"
sections run inputs that take a moment now and would take minutes each if a
quadratic or cubic pass came back (the library has no clock, so they are not
timed): 19,905 clauses through `cnfClauses` and `dnfTerms` in both nestings,
single clauses of 200,000 literals, `vars` and `tseitin` over 200,000
distinct names, and `subformulas` of 100,000-long chains; each pins the exact
result. Beside them, `cnfClauses` / `dnfTerms`, `vars` and `subformulas` are
compared with direct transcriptions of their definitions on every small
formula and on fixed pseudo-random ones, and there are cases for `depth` of
unbalanced formulas, error offsets after three-byte symbols and quoted
names, table alignment with non-ASCII names and the LaTeX escapes.

Run `make all-tests` to verify identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
