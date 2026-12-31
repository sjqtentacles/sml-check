# sml-check

[![CI](https://github.com/sjqtentacles/sml-check/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-check/actions/workflows/ci.yml)

Pure **property-based testing** for Standard ML, with **integrated rose-tree
shrinking** -- the [Hedgehog](https://hedgehog.qa/) model rather than the
classic QuickCheck one. A generator is a pure function of an explicit seed, so
every run is **deterministic and reproducible**, and the output is
**byte-for-byte identical on MLton and Poly/ML**.

```sml
val prop =
  Check.forAll (Check.listOf (Check.choose (0, 1000)))
    (fn xs => "[" ^ String.concatWith "," (List.map Int.toString xs) ^ "]")
    (fn xs => List.all (fn x => x <= 5) xs)   (* false! *)

val () = print (Check.report (Check.quickCheck prop))
(* *** Failed! Falsifiable (after 2 tests and 7 shrinks):
     counterexample: [6]
     seed: 853C49E6748FEA9B                                *)
```

## Relationship to `sml-test`

`sml-test` already ships a `Prop` substructure with QuickCheck-style property
testing. **sml-check is a deliberate delta, not a duplicate.** The crucial
difference is the *shrinking model*:

| | `sml-test`'s `Prop` | `sml-check` |
|---|---|---|
| shrinking | a separate `shrink : 'a -> 'a list` bolted onto each generator | **integrated**: each value carries a lazy **rose tree** of smaller candidates |
| `map` / `bind` | **discard** shrinking (`shrink = fn _ => []`) and the printer | **preserve** shrinking and render the real value |
| `filter` / `suchThat` | n/a | prune the shrink tree to satisfying candidates |
| combinators | `int/real/bool/char/string/list/tuple2/oneof/choose` | also `frequency`, `sized`, `resize`, `suchThat`, `elements`, `vectorOf`, `option`, `tuple3`, and the words, bytes, UTF-8, collection and recursive generators below |
| explicit shrinker | n/a | `forAllShrink`, `shrinkWith`, `fromRose` |
| coverage stats | n/a | `classify` / `label` / `collect`, `cover` requirements, `tabulate` tables |
| discards, replay | n/a | `implies` / `discard`, `recheck` of a single failing case |
| RNG | a private SplitMix64 | the **shared `sml-prng`** SplitMix64 (seeds line up across the ecosystem) |
| `sml-test` bridge | native | `Check.toTest` wraps a property as a `Test.test` |

In short: because the shrink tree travels *with* the value, structure-building
combinators keep shrinking for free, and the minimal counterexample is always
the genuine reduced value (never a `<mapped>` placeholder).

## Layout

```
src/
  check.sig       signature CHECK
  check.sml       implementation (Check :> CHECK)
  sources.mlb     basis + vendored deps + check, in dependency order
  sml-check.mlb   public basis re-export
lib/github.com/sjqtentacles/
  sml-prng/       vendored, byte-identical to upstream (shared RNG)
  sml-test/       vendored, byte-identical to upstream (Test bridge)
test/             the library's own test suite (496 checks)
examples/         the worked example run by `make example`
```

This is **Layout B**: own sources under `src/`, dependencies vendored under
`lib/github.com/sjqtentacles/`. The vendored trees are exact copies of their
upstream `origin/main` (verified with `diff -rq`).

## Building / testing

```
make test        # build + run under MLton
make test-poly   # build + run under Poly/ML (via tools/polybuild)
make verify-identical   # byte-compare the two test outputs
make all-tests   # both, and the comparison
make example     # build + run the worked example (examples/output.txt is its output)
make example-poly
make clean
```

Both compilers print `496 passed, 0 failed`, byte-identically
(`make verify-identical` compares the two outputs).

## Generators (`Check`)

A `'a gen` is `size -> seed -> 'a rose`, pure and reproducible. Combinators:

- **Core**: `map`, `map2`, `bind`, `pure`, `noShrink`, `filter`, `suchThat`.
- **Size**: `sized`, `resize`, `getSize`, `scale`.
- **Primitives**: `bool`, `int`, `choose (lo,hi)`, `intRange`, `chooseFrom`,
  `real`, `realRange`, `realFrom`, `char`, `charRange`, `string`, `stringOf`.
- **Words and big integers**: `word8`, `word32`, `word64`, `word64Range`,
  `intInfRange`.
- **Characters and text**: `digit`, `lower`, `upper`, `alpha`, `alphaNum`,
  `ascii`, `byteChar`, `codePoint`, `utf8String`, `bytes`, `bytesOfLen`.
- **Choice**: `elements`, `oneof`, `frequency`, `choice`, `weighted`, `option`,
  `either`.
- **Collections**: `listOf`, `listOfLen`, `vectorOf`, `nonEmptyListOf`,
  `listOfRange`, `sublist`, `shuffle`, `permutation`, `uniqueListOf`,
  `assocList`, `vector`, `array`, `tuple2` ... `tuple6`.
- **Recursive structures**: `recursive`, `delay`.
- **Your own shrink tree**: `fromRose`, `shrinkWith`, `roseUnfold`, `roseBind`.

`filter`/`suchThat` retry a rejected value up to 1000 times with a slowly
growing size, then raise `GenFailure`, which `check` reports as a `Failed`
result.

```sml
val chooseFrom  : { lo : int, hi : int, origin : int } -> int gen
val realFrom    : { lo : real, hi : real, origin : real } -> real gen
val word64Range : Word64.word * Word64.word -> Word64.word gen
val intInfRange : IntInf.int * IntInf.int -> IntInf.int gen
val choice      : 'a gen list -> 'a gen
val weighted    : (int * 'a gen) list -> 'a gen
val either      : 'a gen * 'b gen -> ('a, 'b) either gen   (* Left | Right *)
val listOfRange : int * int -> 'a gen -> 'a list gen
val sublist     : 'a list -> 'a list gen
val shuffle     : 'a list -> 'a list gen
val permutation : int -> int list gen
val uniqueListOf : ('a * 'a -> bool) -> 'a gen -> 'a list gen
val assocList   : ''k gen * 'v gen -> (''k * 'v) list gen
val recursive   : 'a gen list -> 'a gen list -> 'a gen     (* leaves, nodes *)
val delay       : (unit -> 'a gen) -> 'a gen
val scale       : (int -> int) -> 'a gen -> 'a gen
```

### How each generator shrinks

Every value carries its shrink tree, and `map`/`bind`/`filter`/`tuple*` keep
it. Candidates are tried in the order listed; minimisation takes the first one
that still fails and starts again from it.

| generator | candidates, in order |
|---|---|
| `choose (lo, hi)`, `int` | toward 0 if it is in range, else toward `lo`: the target, then values halving the distance (`100`: `0, 50, 75, 88, 94, 97, 99`) |
| `chooseFrom` | the same, toward `origin` |
| `bool` | `true` to `false` |
| `real`, `realRange` | the target (0.0, or `lo`) only |
| `realFrom` | the origin, the integer part, then points halving the distance to the origin |
| `char` | toward `#"a"`; `charRange` toward its lower bound |
| `digit` ... `alphaNum` | toward the first character of the class; `ascii`, `byteChar` toward `#"a"` |
| `word8`/`32`/`64`, `word64Range` | toward `0w0` (toward `lo`), halving |
| `intInfRange` | toward 0, or the bound nearest 0 |
| `codePoint` | numerically toward `#"a"` (97), across the UTF-8 length classes and over the surrogates |
| `elements` | toward the first element |
| `oneof`, `frequency` | within the alternative that was drawn, never to another |
| `choice`, `weighted`, `either`, `recursive` | to an earlier alternative (run on the same state; `weighted` skips weight 0), then within the one drawn |
| `option` | `SOME x` to `NONE`, then `x` |
| `listOf`, `nonEmptyListOf`, `string`, `stringOf` | the list without each single element, then each element's own shrinks |
| `listOfLen`, `vectorOf`, `bytesOfLen` | each element's shrinks; the length is fixed |
| `listOfRange`, `vector`, `array`, `bytes`, `utf8String`, `sublist`, `uniqueListOf`, `assocList` | everything removed, then each aligned half, quarter, ..., single element (never below the minimum length), then each element's shrinks |
| `shuffle`, `permutation` | the original order, then one more element put in place |
| `tuple2` ... `tuple6` | the first component, then the next |
| `bind g k` | `g`'s value (with `k` run again on it), then the value of `k` |
| `filter` | the underlying candidates that satisfy the predicate |
| `noShrink` | none |

`listOf` and `listOfRange` hold the same lists for the same seed
(`sized (fn n => listOfRange (0, n) g)` draws what `listOf g` draws), and
`choice`/`weighted`/`chooseFrom`/`realFrom` draw what `oneof`/`frequency`/
`choose`/`realRange` draw. Only the shrink trees differ: the older generators
keep the trees they have always had, so a seed gives the counterexample and
the shrink count it gave before.

Shrinking is greedy, so it stops at a **local** minimum: a value none of
whose candidates fails. `sum xs < 100` over `listOf (choose (0, 100))` ends at
`[63, 37]` at the default seed. No element can be removed and neither can be
lowered alone without the sum passing, and no candidate lowers one element
while raising another.

### Writing a generator with its own shrink tree

```sml
(* keep the values, replace the shrinking *)
val even = Check.shrinkWith (fn n => if n >= 2 then [n - 2] else [])
             (Check.map (fn n => 2 * n) (Check.choose (0, 50)))

(* build the tree yourself from the size and a seed *)
fun countdown n = Check.Rose (n, fn () => if n > 0 then [countdown (n - 1)] else [])
val g = Check.fromRose (fn size => fn seed =>
          countdown (Word64.toInt (seed mod Word64.fromInt (size + 1))))
```

`roseUnfold shr x` is the tree `shrinkWith` uses; it stops unfolding at depth
10000, so a shrinker that offers a value again cannot loop. A tree given to
`fromRose` should be finite: `check` follows it to the end, and only
`checkWith` cuts it off at `maxShrinks`.

Recursive generators refer to themselves through `delay`:

```sml
datatype expr = Lit of int | Neg of expr | Add of expr * expr
fun genExpr () =
  Check.recursive
    [ Check.map Lit (Check.choose (0, 9)) ]                      (* leaves *)
    [ Check.map Neg (Check.delay genExpr)                        (* nodes  *)
    , Check.map2 (fn a => fn b => Add (a, b))
        (Check.delay genExpr) (Check.delay genExpr) ]
```

## Properties

```sml
val forAll       : 'a gen -> ('a -> string) -> ('a -> bool) -> property
val forAllP      : 'a gen -> ('a -> string) -> ('a -> prop) -> property
val forAllShrink : 'a gen -> ('a -> 'a list) -> ('a -> string) -> ('a -> bool) -> property
val forAllShrinkP : 'a gen -> ('a -> 'a list) -> ('a -> string) -> ('a -> prop) -> property
val forAll2      : 'a gen * ('a -> string) -> 'b gen * ('b -> string)
                   -> ('a * 'b -> bool) -> property     (* forAll2P, forAll3, forAll3P *)

val check      : { seed : Word64.word, numTests : int } -> property -> result
val quickCheck : property -> result            (* defaults: 100 tests, fixed seed *)
val report     : result -> string
val toTest     : string -> property -> Test.test
```

`forAll` shrinks via the generator's **integrated** tree; `forAllShrink` lets
you override it with an explicit shrinker (at most 10000 shrink steps).

A `prop` is what a `forAllP` body returns. Build one from `tt`, `ff` or
`bool' b`, and wrap it:

| | |
|---|---|
| `classify cond "tag"`, `label "tag"`, `collect s`, `collectWith show x` | tally the case under a label; `report` prints the share of each |
| `implies cond p`, `impliesLazy cond (fn () => p)`, `discard` | a case that does not count: it is replaced by another one |
| `counterexample "line"` | an extra line under the failing value |
| `eq show (a, b)` | equality that reports both sides |
| `cover pct cond "tag"` | require `pct` percent of the cases to be tagged (to one decimal; half a tenth rounds up) |
| `tabulate "table" values` | count values in a named table |

and combine whole properties:

| | |
|---|---|
| `conjoin ps`, `disjoin ps` | all, or one, of the parts must hold |
| `expectFailure p` | the run succeeds when a case fails |
| `withTests n p`, `once p`, `withMaxSize m p` | fix the number of cases or the largest size for this property |

### Sizes

Case `i` of `n` runs at size `1 + ((i - 1) * (maxSize - 1)) div (n - 1)`:
size 1 first, `maxSize` (100 unless set) last, and `maxSize` when there is a
single case. `listOf`, `string`, `int` and the other sized generators grow
with it, so early cases are small.

A discarded case is retried at the same size, plus one for every ten
discards the run has had so far (never above `maxSize`). So
`implies (length xs >= 3) ...` over `listOf`, which no case of size 1 or 2
can meet, costs twenty-odd discards and then runs normally. A run without
discards has exactly the sizes of the formula.

### Configured runs, and replaying a failure

`check` returns the `result` it always has. `checkWith` takes a full
configuration and returns an `outcome`, which says more:

```sml
type config = { seed : Word64.word, numTests : int, maxSize : int
              , maxShrinks : int, maxDiscard : int }
val defaultConfig : config       (* default seed, 100, 100, 10000, 1000 *)

datatype outcome =
    Success of stats | Failure of failure | GaveUp of stats
  | InsufficientCoverage of stats | NoExpectedFailure of stats
  | FailedAsExpected of failure

val checkWith     : config -> property -> outcome
val recheck       : { caseSeed : Word64.word, size : int } -> property -> outcome
val reportOutcome : outcome -> string
val toResult      : outcome -> result
val isSuccess     : outcome -> bool
val toTestWith    : config -> string -> property -> Test.test
```

A `failure` holds the counterexample, its `counterexample` notes, the
exception the body raised (`exn`: the exception's name, with the message for
`Fail` and `Test.TestFailure`), and the failing case's own `caseSeed` and
`size`. `reportOutcome` prints them:

```
*** Failed! Falsifiable (after 9 tests and 4 shrinks):
  counterexample: Neg (Neg (Lit 1))
  left:  ~1
  right: 1
  seed: 853C49E6748FEA9B
  replay: recheck {caseSeed = 0wx5261ABC3A00835F4, size = 9}
```

The `seed` line reproduces the failure only together with the same number of
tests, because the sizes depend on it. The `replay` line does not:
`Check.recheck {caseSeed = 0wx5261ABC3A00835F4, size = 9} prop` runs that one
case again, whatever came before it.

`check`, `quickCheck` and `toTest` run the same properties. They report a run
that gave up, missed its coverage or did not fail as expected as a `Failed`
result whose counterexample is `<gave up: ...>`, `<insufficient coverage:
...>` or `<expected a failure, ...>`, and append `counterexample` notes to the
counterexample.

### What raises

- `Domain`, when a generator or setting is built with bad arguments:
  `choose`/`intRange`/`charRange`/`word64Range`/`intInfRange` with `lo > hi`;
  `chooseFrom`/`realFrom` with the origin outside the range (`realFrom` also
  on a bound that is not finite, or when `hi - lo` overflows); `oneof`/`choice`/`elements`/`frequency`/
  `weighted` with an empty list; `frequency`/`weighted` with a total weight
  of 0, `weighted` with a negative weight; `recursive` without leaves;
  `listOfRange` with `lo < 0` or `lo > hi`; `permutation` with `n < 0`;
  `withTests`/`withMaxSize`/`check`/`checkWith` with a negative count;
  `recheck` with a negative size.
  `realRange` does not check its bounds.
- `GenFailure`, from `filter`/`suchThat` after 1000 rejected tries. Inside
  `check` and `checkWith` it becomes a failed result; `generate` and `sampleN`
  let it out.
- An exception raised by a property body is caught: the case fails.
  `checkWith` records which exception it was.
- An exception raised by a printer or a user shrinker is not caught.

### Printers

`Check.Show` has the printers `forAll` asks for, identical under both
compilers and, apart from `real`, in SML syntax:

```sml
Check.Show.int ~5                                   (* "~5" *)
Check.Show.list Check.Show.int [1, 2]               (* "[1, 2]" *)
Check.Show.option Check.Show.string (SOME "a\n")    (* "SOME \"a\\n\"" *)
Check.Show.pair (Check.Show.int, Check.Show.bool) (1, true)   (* "(1, true)" *)
Check.Show.record [("x", "1"), ("y", "2")]          (* "{x = 1, y = 2}" *)
```

Also `bool`, `unit`, `char`, `word64`, `real`, `vector` and `triple`.
`Show.real` does not use `Real.toString`, which differs between the
compilers. It prints fixed-point with the fewest decimals, up to 15, that read
back as the same real (`0.5`, `30`, `~2.25`), and otherwise 17 significant
digits in E notation (`1.0 / 3.0` is `3.3333333333333331E~1`). The text reads
back equal with `Real.fromString`, but it is not an SML literal (`30`, not
`30.0`), it is not always the shortest form, and a very large real is printed
in full (`1E23` as `99999999999999991611392`).

### Bridging into an `sml-test` suite

```sml
val suites =
  [ Test.suite "list laws"
      [ Check.toTest "rev is an involution"
          (Check.forAll (Check.listOf Check.int)
             (fn _ => "<list>")
             (fn xs => List.rev (List.rev xs) = xs)) ] ]
val ok = Test.run suites
```

`toTestWith config` does the same with a configuration, and puts the
exception and the `recheck` argument in the failure text.

## Worked example

`make example` runs the following and writes
[`examples/output.txt`](examples/output.txt). The output is deterministic
(fixed seed) and identical on both compilers:

```
sml-check :: worked example
===========================

------------------------------------------------------------
1. A FALSE property -- shrunk to a minimal counterexample
  claim: every element of an int list is <= 5

*** Failed! Falsifiable (after 2 tests and 7 shrinks):
  counterexample: [6]
  seed: 853C49E6748FEA9B

------------------------------------------------------------
2. A property that holds
  claim: rev (rev xs) = xs

+++ OK, passed 100 tests.

------------------------------------------------------------
3. Coverage statistics (classify)
  claim: 0 <= n <= 100 over choose (0, 100)

+++ OK, passed 100 tests.
  56% upper half
  50% even
  50% odd
  44% lower half

------------------------------------------------------------
4. A recursive generator, and a failure to replay
  claim: eval (simplify e) = eval e

*** Failed! Falsifiable (after 9 tests and 4 shrinks):
  counterexample: Neg (Neg (Lit 1))
  left:  ~1
  right: 1
  seed: 853C49E6748FEA9B
  replay: recheck {caseSeed = 0wx5261ABC3A00835F4, size = 9}

  the same case, run alone with recheck:

*** Failed! Falsifiable (after 1 tests and 4 shrinks):
  counterexample: Neg (Neg (Lit 1))
  left:  ~1
  right: 1
  seed: 5261ABC3A00835F4
  replay: recheck {caseSeed = 0wx5261ABC3A00835F4, size = 9}

------------------------------------------------------------
5. Discards, a coverage requirement and a table
  claim: (n div d) * d + n mod d = n, for d <> 0

+++ OK, passed 100 tests; 7 discarded.
  43.0% divisor above 5 (required 30.0%)
  sign of n mod d (100 values):
    37.0% positive
    35.0% zero
    28.0% negative

------------------------------------------------------------
```

The headline case shows integrated shrinking at work: a random failing list
of large integers is reduced all the way to the minimal counterexample `[6]`.
Case 4 generates expression trees with `recursive` and reruns its failing
case alone with `recheck`; case 5 discards zero divisors, requires a share of
large ones with `cover`, and counts remainders in a `tabulate` table.

## Determinism

Everything is pure and seeded. Randomness comes from the shared `sml-prng`
SplitMix64; all arithmetic is on `Word64`, so the generated cases, the minimal
counterexample, and the printed report are byte-identical across MLton and
Poly/ML. No wall-clock, no unseeded RNG, no FFI.

## License

MIT. See [LICENSE](LICENSE).
