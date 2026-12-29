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
| combinators | `int/real/bool/char/string/list/tuple2/oneof/choose` | also `frequency`, `sized`, `resize`, `suchThat`, `elements`, `vectorOf`, `option`, `tuple3` |
| explicit shrinker | n/a | `forAllShrink` |
| coverage stats | n/a | `classify` / `label` / `collect` |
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
test/             the library's own test suite (50 checks)
examples/         the worked example run by `make example`
```

This is **Layout B**: own sources under `src/`, dependencies vendored under
`lib/github.com/sjqtentacles/`. The vendored trees are exact copies of their
upstream `origin/main` (verified with `diff -rq`).

## Building / testing

```
make test        # build + run under MLton
make test-poly   # build + run under Poly/ML (via tools/polybuild)
make all-tests   # run under both
make example     # build + run the worked example (writes examples/output.txt)
make clean
```

Both compilers print `50 passed, 0 failed`, byte-identically.

## Generators (`Check`)

A `'a gen` is `size -> seed -> 'a rose`, pure and reproducible. Combinators:

- **Core**: `map`, `map2`, `bind`, `pure`, `noShrink`, `filter`, `suchThat`.
- **Size**: `sized`, `resize`, `getSize`.
- **Primitives**: `bool`, `int`, `choose (lo,hi)`, `intRange`, `real`,
  `realRange`, `char`, `charRange`, `string`, `stringOf`.
- **Combinators**: `elements`, `oneof`, `frequency`, `option`, `listOf`,
  `listOfLen`, `vectorOf`, `nonEmptyListOf`, `tuple2`, `tuple3`.

Each primitive carries integrated shrinking (ints/chars shrink toward a target,
lists shrink by dropping elements then shrinking them, `option` shrinks
`SOME x` toward `NONE`), and `map`/`bind`/`filter`/`tuple*` propagate it.

`filter`/`suchThat` retry a rejected value up to 1000 times with a slowly
growing size, then raise `GenFailure`, which `check` reports as a `Failed`
result.

## Properties

```sml
val forAll       : 'a gen -> ('a -> string) -> ('a -> bool) -> property
val forAllP      : 'a gen -> ('a -> string) -> ('a -> prop) -> property
val forAllShrink : 'a gen -> ('a -> 'a list) -> ('a -> string) -> ('a -> bool) -> property

val check      : { seed : Word64.word, numTests : int } -> property -> result
val quickCheck : property -> result            (* defaults: 100 tests, fixed seed *)
val report     : result -> string
val toTest     : string -> property -> Test.test
```

`forAll` shrinks via the generator's **integrated** tree; `forAllShrink` lets
you override it with an explicit shrinker (at most 10000 shrink steps). Inside `forAllP`, `classify cond
"tag"`, `label "tag"`, and `collect (render x)` accumulate coverage statistics
that `report` prints.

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
```

The headline case shows integrated shrinking at work: a random failing list
of large integers is reduced all the way to the minimal counterexample `[6]`.

## Determinism

Everything is pure and seeded. Randomness comes from the shared `sml-prng`
SplitMix64; all arithmetic is on `Word64`, so the generated cases, the minimal
counterexample, and the printed report are byte-identical across MLton and
Poly/ML. No wall-clock, no unseeded RNG, no FFI.

## License

MIT. See [LICENSE](LICENSE).
