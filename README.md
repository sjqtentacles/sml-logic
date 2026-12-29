# sml-logic

[![CI](https://github.com/sjqtentacles/sml-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-logic/actions/workflows/ci.yml)

A **propositional-logic toolkit** in pure Standard ML: a concrete-syntax
parser and pretty-printer, truth tables, the tautology / satisfiability /
equivalence decision procedures, and the **NNF / CNF / DNF** normal-form
transforms.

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
| `\|`,  `\|\|`         | disjunction      | left              |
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
end
```

## Example

```sml
val true = Logic.isTautology (Logic.parse "a -> a")
val true = Logic.isContradiction (Logic.parse "a & !a")
val true = Logic.equiv (Logic.parse "!(a & b)") (Logic.parse "!a | !b")   (* De Morgan *)

val p = Logic.parse "a & b | !c -> d"
val "a & b | !c -> d" = Logic.pretty p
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
  demo.sml     parse, truth table, classify, normal forms
test/
  harness.sml / test.sml                  67 reference checks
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
Run `make all-tests` to verify identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
