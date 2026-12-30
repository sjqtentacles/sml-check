(* check_test.sml

   Tests for sml-check. We drive the framework with the legacy `Harness` (so
   the meta-tests do not depend on `sml-test`'s own assertion combinators),
   and assert on deterministic outcomes: every property here uses FIXED seeds,
   so the minimal counterexamples are byte-identical across MLton and Poly/ML.

   The headline behaviour under test is INTEGRATED ROSE-TREE SHRINKING:
   shrinking survives `map`/`bind`/`filter`, which the `sml-test.Prop` model
   cannot do (its `map`/`bind` discard shrinking). *)

structure CheckTests =
struct
  open Harness
  structure C = Check

  fun ceOf (C.Failed { counterexample, ... }) = counterexample
    | ceOf (C.Passed _) = "<passed>"
  fun isPassed (C.Passed _) = true | isPassed _ = false
  fun isFailed (C.Failed _) = true | isFailed _ = false
  fun shrinksOf (C.Failed { shrinks, ... }) = shrinks | shrinksOf _ = ~1
  fun testsOf (C.Passed { tests, ... }) = tests
    | testsOf (C.Failed { tests, ... }) = tests

  (* run a property with the library defaults *)
  fun qc p = C.quickCheck p

  fun run () =
    let
      (* ---- generators are deterministic & seeded ------------------- *)
      val () = section "generators: deterministic & seeded"
      val s0 = C.defaultSeed
      val a = C.sampleN 8 s0 C.bool
      val b = C.sampleN 8 s0 C.bool
      val () = check "sampleN bool is reproducible" (a = b)

      val sevens = C.sampleN 10 s0 (C.choose (7, 7))
      val () = check "choose(7,7) is constant 7"
                 (List.all (fn n => n = 7) sevens)

      val inRange = C.sampleN 50 s0 (C.choose (3, 9))
      val () = check "choose(3,9) stays in range"
                 (List.all (fn n => n >= 3 andalso n <= 9) inRange)

      val printable = C.sampleN 50 s0 C.char
      val () = check "char is printable ASCII"
                 (List.all (fn c => Char.ord c >= 32 andalso Char.ord c <= 126)
                    printable)

      (* ---- integrated shrinking on primitives ---------------------- *)
      val () = section "integrated shrinking: primitives"
      val r1 = qc (C.forAll (C.choose (0, 100)) Int.toString (fn n => n < 5))
      val () = check "n<5 falsifies" (isFailed r1)
      val () = checkString "n<5 shrinks to minimal 5" ("5", ceOf r1)
      val () = check "n<5 took shrink steps" (shrinksOf r1 > 0)

      val r2 = qc (C.forAll (C.choose (~100, 100)) Int.toString (fn n => n >= 0))
      val () = checkString "n>=0 shrinks to minimal ~1" ("~1", ceOf r2)

      (* ---- shrinking survives map / bind --------------------------- *)
      val () = section "integrated shrinking: survives map / bind"
      val rMap =
        qc (C.forAll (C.map (fn n => 2 * n) (C.choose (0, 100)))
              Int.toString (fn m => m < 10))
      val () = checkString "map preserves shrinking (minimal 10)"
                 ("10", ceOf rMap)

      val rBind =
        qc (C.forAll (C.bind (C.choose (0, 100)) (fn n => C.pure (n + 1)))
              Int.toString (fn m => m < 5))
      val () = checkString "bind preserves shrinking (minimal 5)"
                 ("5", ceOf rBind)

      (* ---- filter / suchThat --------------------------------------- *)
      val () = section "filter / suchThat"
      val evens = C.sampleN 40 s0 (C.filter (fn n => n mod 2 = 0) (C.choose (0, 100)))
      val () = check "filter keeps only evens"
                 (List.all (fn n => n mod 2 = 0) evens)
      val rFilt =
        qc (C.forAll (C.suchThat (C.choose (0, 100)) (fn n => n > 0))
              Int.toString (fn n => n > 0))
      val () = check "suchThat values satisfy predicate (passes)" (isPassed rFilt)

      (* ---- list / string shrinking --------------------------------- *)
      val () = section "list / string shrinking"
      val rList =
        qc (C.forAll (C.listOf (C.choose (0, 100)))
              (fn xs => "[" ^ String.concatWith "," (List.map Int.toString xs) ^ "]")
              (fn xs => List.all (fn x => x <= 3) xs))
      val () = checkString "list shrinks to minimal [4]" ("[4]", ceOf rList)

      val rStr =
        qc (C.forAll C.string (fn s => "\"" ^ s ^ "\"") (fn s => size s = 0))
      val () = check "string shrinks to a single char (len-3 render)"
                 (String.size (ceOf rStr) = 3)

      (* ---- forAllShrink: explicit user shrinker -------------------- *)
      val () = section "forAllShrink (explicit shrinker)"
      val rFS =
        qc (C.forAllShrink (C.choose (0, 100))
              (fn n => if n > 0 then [n - 1] else [])
              Int.toString (fn n => n < 5))
      val () = checkString "forAllShrink reaches minimal 5" ("5", ceOf rFS)

      (* ---- classify / collect / labels ----------------------------- *)
      val () = section "classify / label / collect"
      val rClass =
        qc (C.forAllP (C.choose (0, 100)) Int.toString
              (fn n =>
                 C.classify (n mod 2 = 0) "even"
                   (C.classify (n mod 2 <> 0) "odd"
                      (C.bool' (n >= 0)))))
      val () = check "classified property passes" (isPassed rClass)
      val () = check "report mentions 'even'"
                 (String.isSubstring "even" (C.report rClass))
      val () = check "report mentions 'odd'"
                 (String.isSubstring "odd" (C.report rClass))

      val rColl =
        qc (C.forAllP (C.choose (1, 3)) Int.toString
              (fn n => C.collect ("n=" ^ Int.toString n) (C.bool' (n >= 1))))
      val () = check "collect label appears in report"
                 (String.isSubstring "n=" (C.report rColl))

      (* ---- passing properties -------------------------------------- *)
      val () = section "passing properties"
      val rRev =
        qc (C.forAll (C.listOf C.int)
              (fn _ => "<list>")
              (fn xs => List.rev (List.rev xs) = xs))
      val () = check "rev . rev = id passes" (isPassed rRev)
      val () = check "passing property ran all cases" (testsOf rRev = C.defaultNumTests)

      val rLen =
        qc (C.forAll (C.listOf (C.choose (0, 9)))
              (fn _ => "<list>")
              (fn xs => length (List.map (fn x => x + 1) xs) = length xs))
      val () = check "map preserves length passes" (isPassed rLen)

      val rTup =
        qc (C.forAll (C.tuple2 (C.choose (0, 9), C.bool))
              (fn _ => "<tuple>")
              (fn (n, _) => n >= 0))
      val () = check "tuple2 property passes" (isPassed rTup)

      val rOpt =
        qc (C.forAll (C.option (C.choose (0, 9)))
              (fn _ => "<opt>")
              (fn opt => case opt of NONE => true | SOME n => n >= 0))
      val () = check "option property passes" (isPassed rOpt)

      val rFreq =
        qc (C.forAll (C.frequency [(1, C.pure 0), (3, C.choose (1, 5))])
              Int.toString (fn n => n >= 0 andalso n <= 5))
      val () = check "frequency property passes" (isPassed rFreq)

      val rElem =
        qc (C.forAll (C.elements [10, 20, 30]) Int.toString
              (fn n => n = 10 orelse n = 20 orelse n = 30))
      val () = check "elements property passes" (isPassed rElem)

      val rVec =
        qc (C.forAll (C.vectorOf 4 C.bool) (fn _ => "<vec>")
              (fn xs => length xs = 4))
      val () = check "vectorOf produces fixed length" (isPassed rVec)

      (* ---- determinism --------------------------------------------- *)
      val () = section "determinism"
      val p = C.forAll (C.choose (0, 100)) Int.toString (fn n => n < 5)
      val d1 = C.check { seed = 0wx1234, numTests = 100 } p
      val d2 = C.check { seed = 0wx1234, numTests = 100 } p
      val () = check "same seed gives same counterexample" (ceOf d1 = ceOf d2)
      val () = checkString "fixed seed minimal counterexample" ("5", ceOf d1)

      (* ---- shrinkers that never stop -------------------------------- *)
      val () = section "forAllShrink: shrinking is bounded"
      val rLoop =
        qc (C.forAllShrink (C.choose (~10, ~1)) (fn n => [n div 2])
              Int.toString (fn n => n >= 0))
      val () = checkString "shrinker stuck at ~1 still reports ~1" ("~1", ceOf rLoop)
      val () = checkInt "and stops at the step limit" (10000, shrinksOf rLoop)
      val rLong =
        qc (C.forAllShrink (C.choose (5000, 6000)) (fn n => [n - 1])
              Int.toString (fn n => n < 5))
      val () = checkString "a long finite chain still reaches 5" ("5", ceOf rLong)

      (* ---- filter: growing size, exhaustion ------------------------- *)
      val () = section "filter: growth and exhaustion"
      val c = C.choose (0, 100)
      val rGrow =
        qc (C.forAll (C.filter (fn xs => length xs >= 3) (C.listOf c))
              (fn _ => "") (fn xs => length xs >= 3))
      val () = check "a filter no small size satisfies passes" (isPassed rGrow)
      val () = checkInt "over all cases" (C.defaultNumTests, testsOf rGrow)
      val never = C.filter (fn _ => false) c
      val rNever = qc (C.forAll never Int.toString (fn _ => true))
      val () = checkString "an unsatisfiable filter is a Failed result"
                 ("<generator failed: filter: no value satisfied the \
                  \predicate in 1000 tries>", ceOf rNever)
      val () = checkInt "reported on the first test" (1, testsOf rNever)
      val () = check "sampleN raises GenFailure"
                 ((ignore (C.sampleN 1 s0 never); false)
                  handle C.GenFailure _ => true)
      (* 0 is the first shrink offered, and no value can be generated from it:
         that candidate is dropped and shrinking goes on *)
      val rDep =
        qc (C.forAll
              (C.bind (C.choose (0, 1000)) (fn n =>
                 C.filter (fn m => m > 0) (C.pure n)))
              Int.toString (fn n => n < 5))
      val () = checkString "shrinking skips a value the filter rules out"
                 ("5", ceOf rDep)

      (* ---- independent draws ---------------------------------------- *)
      val () = section "sampleN / filter: independent draws"
      val c3 = C.tuple3 (c, c, c)
      (* sample i is the generator run at the i-th output word of the seed *)
      val (ws, _) = Prng.SplitMix64.words 5 (Prng.SplitMix64.seed s0)
      val () = check "sampleN reseeds every sample"
                 (C.sampleN 5 s0 c3
                  = List.map (fn w => C.root (#1 (C.generate c3 100 w))) ws)
      fun chained ((_, b, _) :: (rest as (a, _, _) :: _)) = a = b andalso chained rest
        | chained _ = true
      val () = check "a tuple does not start with the previous middle value"
                 (not (chained (C.sampleN 3 s0 c3)))
      val tried = ref [] : (int * int * int) list ref
      val _ = (C.sampleN 1 s0
                 (C.filter (fn t => (tried := t :: !tried; length (!tried) >= 4)) c3))
      val () = checkInt "filter tried four tuples" (4, length (!tried))
      val () = check "retries do not reuse the rejected draws"
                 (not (chained (List.rev (!tried))))

      val () = check "a value that passes at once is not changed by filter"
                 (List.all
                    (fn w => C.root (#1 (C.generate (C.filter (fn _ => true) c3) 100 w))
                             = C.root (#1 (C.generate c3 100 w))) ws)

      (* ---- label / numTests accounting ------------------------------ *)
      val () = section "label and test counts"
      val rTwice =
        qc (C.forAllP (C.choose (0, 9)) Int.toString
              (fn _ => C.label "a" (C.label "b" (C.label "a" C.tt))))
      val () = checkString "a label repeated in one case counts once"
                 ("+++ OK, passed 100 tests.\n  100% a\n  100% b\n", C.report rTwice)
      val alwaysFalse = C.forAll C.bool Bool.toString (fn _ => false)
      val () = check "negative numTests raises Domain"
                 ((ignore (C.check { seed = 0w1, numTests = ~5 } alwaysFalse); false)
                  handle Domain => true)
      val () = checkInt "zero numTests runs nothing"
                 (0, testsOf (C.check { seed = 0w1, numTests = 0 } alwaysFalse))

      (* ---- report -------------------------------------------------- *)
      val () = section "report"
      val () = check "report of Passed mentions 'passed'"
                 (String.isSubstring "passed" (C.report rRev))
      val () = check "report of Failed mentions the counterexample"
                 (String.isSubstring "5" (C.report r1))
      val () = check "report of Failed mentions the seed"
                 (String.isSubstring "seed" (C.report r1))

      (* ---- toTest bridge into sml-test ----------------------------- *)
      val () = section "toTest bridge"
      val passingSuite =
        Test.suite "bridged"
          [ C.toTest "always true"
              (C.forAll (C.choose (0, 10)) Int.toString (fn _ => true)) ]
      (* construct a failing bridged test too (exercises the failure path
         when later run inside a real suite) *)
      val _ =
        C.toTest "always false"
          (C.forAll (C.choose (0, 10)) Int.toString (fn _ => false))
      val bridgeOk = Test.run [passingSuite]
      val () = check "toTest of a passing property runs green" bridgeOk
    in
      ()
    end
end
