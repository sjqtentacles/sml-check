(* check_more_test.sml

   The second half of the suite: every export that check_test.sml does not
   reach, the argument checks, and the generators, property combinators,
   printers and configurable runner added after it.

   Expected values are either computed here by other means (the vendored
   SplitMix64 called directly, a decoder written in this file, plain list
   functions) or are counterexamples that follow from the property alone: a
   greedy shrink can only stop at a value none of whose candidates fails. The
   few that depend on the seed are marked "pinned". *)

structure CheckMoreTests =
struct
  open Harness
  structure C = Check
  structure S = Check.Show
  structure R = Prng.SplitMix64

  val s0 = C.defaultSeed
  val showInts = S.list S.int

  (* 100 seeds, and the tree a generator makes of one *)
  val seeds = #1 (R.words 100 (R.seed 0wx5EED))
  fun treeOf g size w = #1 (C.generate g size w)
  fun valueOf g size w = C.root (treeOf g size w)
  fun roots ts = List.map C.root ts
  fun childRoots t = roots (C.children t)
  fun take (xs, n) = List.take (xs, Int.min (n, length xs))

  (* `ok (parent, child)` on every edge within `depth` levels, following the
     first `width` children of each node *)
  fun edges ok depth width t =
    depth = 0 orelse
    let val cs = C.children t in
      List.all (fn c => ok (C.root t, C.root c)) cs
      andalso List.all (edges ok (depth - 1) width) (take (cs, width))
    end

  (* steps to a leaf taking the child `pick` chooses, or ~1 past the cap *)
  fun pathLen pick t =
    let
      fun go (t, n) =
        if n > 20000 then ~1
        else case C.children t of [] => n | cs => go (pick cs, n + 1)
    in go (t, 0) end

  fun allSeeds f = List.all f seeds
  fun raisesDomain f = (ignore (f ()); false) handle Domain => true

  fun ceOf (C.Failed { counterexample, ... }) = counterexample
    | ceOf (C.Passed _) = "<passed>"
  fun shrinksOf (C.Failed { shrinks, ... }) = shrinks | shrinksOf _ = ~1
  fun isPassed (C.Passed _) = true | isPassed _ = false

  fun run' p = C.checkWith C.defaultConfig p
  fun ce (C.Failure { counterexample, ... }) = counterexample
    | ce (C.FailedAsExpected { counterexample, ... }) = counterexample
    | ce (C.Success _) = "<success>"
    | ce (C.GaveUp _) = "<gave up>"
    | ce (C.InsufficientCoverage _) = "<insufficient coverage>"
    | ce (C.NoExpectedFailure _) = "<no expected failure>"
  fun minimal g show pred = ce (run' (C.forAll g show pred))

  fun sorted (a :: (rest as b :: _)) = a <= b andalso sorted rest
    | sorted (_ : int list) = true
  fun sum xs = List.foldl (op +) 0 xs
  fun distinctInts [] = true
    | distinctInts (x :: xs) =
        not (List.exists (fn y => y = (x : int)) xs) andalso distinctInts xs
  fun isSubsequence ([], _) = true
    | isSubsequence (_, []) = false
    | isSubsequence (x :: xs, y :: ys) =
        if x = (y : int) then isSubsequence (xs, ys) else isSubsequence (x :: xs, ys)
  fun insertSorted (x : int, []) = [x]
    | insertSorted (x, y :: ys) = if x <= y then x :: y :: ys else y :: insertSorted (x, ys)
  fun sortInts xs = List.foldl insertSorted [] xs

  (* A strict UTF-8 decoder, independent of the library's encoder: NONE on a
     stray or missing continuation byte, an overlong form, a surrogate, or a
     value above 10FFFF. *)
  fun decodeUtf8 (s : string) : int list option =
    let
      val n = size s
      fun byte i = Char.ord (String.sub (s, i))
      fun cont i = i < n andalso byte i >= 128 andalso byte i < 192
      fun go (i, acc) =
        if i >= n then SOME (List.rev acc)
        else
          let val b = byte i in
            if b < 128 then go (i + 1, b :: acc)
            else if b >= 194 andalso b < 224 andalso cont (i + 1) then
              go (i + 2, ((b - 192) * 64 + (byte (i + 1) - 128)) :: acc)
            else if b >= 224 andalso b < 240 andalso cont (i + 1) andalso cont (i + 2) then
              let val v = (b - 224) * 4096 + (byte (i + 1) - 128) * 64 + (byte (i + 2) - 128)
              in if v < 2048 orelse (v >= 55296 andalso v < 57344) then NONE
                 else go (i + 3, v :: acc)
              end
            else if b >= 240 andalso b < 245 andalso cont (i + 1) andalso cont (i + 2)
                    andalso cont (i + 3) then
              let val v = (b - 240) * 262144 + (byte (i + 1) - 128) * 4096
                          + (byte (i + 2) - 128) * 64 + (byte (i + 3) - 128)
              in if v < 65536 orelse v > 1114111 then NONE else go (i + 4, v :: acc) end
            else NONE
          end
    in go (0, []) end

  datatype expr = Lit of int | Neg of expr | Add of expr * expr

  fun depth (Lit _) = 0
    | depth (Neg e) = 1 + depth e
    | depth (Add (a, b)) = 1 + Int.max (depth a, depth b)
  fun showExpr (Lit n) = "Lit " ^ S.int n
    | showExpr (Neg e) = "Neg (" ^ showExpr e ^ ")"
    | showExpr (Add (a, b)) = "Add (" ^ showExpr a ^ ", " ^ showExpr b ^ ")"
  fun genExpr () =
    C.recursive
      [C.map Lit (C.choose (0, 9))]
      [ C.map Neg (C.delay genExpr)
      , C.map2 (fn a => fn b => Add (a, b)) (C.delay genExpr) (C.delay genExpr) ]

  exception Boom

  fun run () =
    let
      val c = C.choose (0, 100)

      (* ---- rose trees ------------------------------------------------ *)
      val () = section "rose trees"
      fun leaf x = C.Rose (x, fn () => [])
      val t3 = C.Rose (3, fn () => [leaf 1, C.Rose (2, fn () => [leaf 0])])
      val () = checkInt "root" (3, C.root t3)
      val () = checkIntList "children" ([1, 2], childRoots t3)
      val () = checkIntList "roseMap maps the root and every level"
                 ([30, 10, 20, 0],
                  let val m = C.roseMap (fn n => n * 10) t3
                  in C.root m :: childRoots m
                     @ childRoots (List.nth (C.children m, 1)) end)
      fun dec n = if n > 0 then [n - 1] else []
      val u3 = C.roseUnfold dec 3
      fun firstPath t = C.root t :: (case C.children t of [] => [] | k :: _ => firstPath k)
      val () = checkIntList "roseUnfold follows the shrinker" ([3, 2, 1, 0], firstPath u3)
      val () = checkIntList "roseUnfold offers every candidate"
                 ([8, 0, 4], childRoots (C.roseUnfold (fn n => if n > 8 then [8, 0, 4] else []) 9))
      val () = checkInt "roseUnfold stops a shrinker that repeats itself at depth 10000"
                 (10000, pathLen hd (C.roseUnfold (fn n => [n]) 7))
      val rb = C.roseBind (C.Rose (2, fn () => [leaf 1, leaf 0]))
                 (fn n => C.Rose (n * 10, fn () => [leaf (n * 10 - 1)]))
      val () = checkInt "roseBind: root" (20, C.root rb)
      val () = checkIntList "roseBind: outer shrinks, then inner" ([10, 0, 19], childRoots rb)
      val rbf = C.roseBind (C.Rose (2, fn () => [leaf 1, leaf 0]))
                  (fn n => if n = 1 then raise C.GenFailure "no" else leaf n)
      val () = checkIntList "roseBind drops an outer shrink that cannot generate"
                 ([0], childRoots rbf)

      (* ---- running a generator --------------------------------------- *)
      val () = section "generate / size / map2 / noShrink"
      val (g3, next3) = C.generate (C.pure 3) 10 s0
      val () = checkInt "generate (pure 3)" (3, C.root g3)
      val () = check "generate returns the seed's first output word as the next seed"
                 (next3 = hd (#1 (R.words 1 (R.seed s0))))
      val () = check "generate is a function of size and seed"
                 (allSeeds (fn w => valueOf (C.listOf c) 20 w = valueOf (C.listOf c) 20 w))
      val () = check "choose draws what the PRNG's intRange draws"
                 (allSeeds (fn w => valueOf (C.choose (~5, 40)) 9 w
                                    = #1 (R.intRange (~5, 40) (R.seed w))))
      val () = checkInt "getSize" (17, valueOf C.getSize 17 s0)
      val () = checkInt "resize" (5, valueOf (C.resize 5 C.getSize) 17 s0)
      val () = checkInt "sized" (42, valueOf (C.sized (fn n => C.pure (n * 2))) 21 s0)
      val () = checkInt "scale" (8, valueOf (C.scale (fn n => n * 2) C.getSize) 4 s0)
      val () = checkInt "scale to a negative size gives 0"
                 (0, valueOf (C.scale (fn n => n - 9) C.getSize) 4 s0)
      val built = ref 0
      val delayed = C.delay (fn () => (built := !built + 1; C.pure 1))
      val () = checkInt "delay does not build the generator when defined" (0, !built)
      val () = checkInt "delay runs it" (1, valueOf delayed 5 s0)
      val () = checkInt "delay builds it once per run" (1, !built)
      val () = check "map2 combines two independent draws"
                 (allSeeds (fn w =>
                    valueOf (C.map2 (fn a => fn b => (a, b)) c C.bool) 5 w
                    = valueOf (C.tuple2 (c, C.bool)) 5 w))
      val () = check "noShrink keeps the value and drops the tree"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.noShrink (C.listOf c)) 30 w
                    in C.root t = valueOf (C.listOf c) 30 w andalso null (C.children t) end))
      val () = check "intRange is choose"
                 (C.sampleN 30 s0 (C.intRange (3, 9)) = C.sampleN 30 s0 (C.choose (3, 9)))

      (* ---- primitives not covered elsewhere -------------------------- *)
      val () = section "real / realRange / charRange / stringOf / oneof / lists / tuple3"
      val () = check "real draws what the PRNG's real01 draws"
                 (allSeeds (fn w => Real.== (valueOf C.real 5 w, #1 (R.real01 (R.seed w)))))
      val () = check "real is in [0, 1)"
                 (List.all (fn r => r >= 0.0 andalso r < 1.0) (C.sampleN 200 s0 C.real))
      val () = check "real offers 0.0 as its only shrink"
                 (allSeeds (fn w =>
                    case C.children (treeOf C.real 5 w) of
                        [z] => Real.== (C.root z, 0.0) andalso null (C.children z)
                      | _ => false))
      val () = check "realRange (2, 5) is 2 + 3u"
                 (allSeeds (fn w =>
                    Real.== (valueOf (C.realRange (2.0, 5.0)) 5 w,
                             2.0 + #1 (R.real01 (R.seed w)) * 3.0)))
      val () = check "realRange stays in range"
                 (List.all (fn r => r >= 2.0 andalso r < 5.0)
                    (C.sampleN 200 s0 (C.realRange (2.0, 5.0))))
      val () = check "realRange shrinks to lo when 0 is outside"
                 (allSeeds (fn w =>
                    case C.children (treeOf (C.realRange (2.0, 5.0)) 5 w) of
                        [z] => Real.== (C.root z, 2.0) | _ => false))
      val () = check "charRange stays in range"
                 (List.all (fn ch => ch >= #"c" andalso ch <= #"x")
                    (C.sampleN 200 s0 (C.charRange (#"c", #"x"))))
      val () = checkString "charRange shrinks to its lower bound" ("#\"c\"",
                 minimal (C.charRange (#"c", #"x")) S.char (fn _ => false))
      val () = check "stringOf uses only the given characters"
                 (List.all (List.all (fn ch => ch >= #"a" andalso ch <= #"c") o explode)
                    (C.sampleN 50 s0 (C.stringOf (C.charRange (#"a", #"c")))))
      val () = check "string has at most `size` characters"
                 (allSeeds (fn w => size (valueOf C.string 12 w) <= 12))
      val alts = C.oneof [C.pure 1, C.choose (10, 19), C.pure 100]
      val oneofSample = C.sampleN 200 s0 alts
      val () = check "oneof yields only values of its alternatives"
                 (List.all (fn n => n = 1 orelse n = 100 orelse (n >= 10 andalso n <= 19))
                    oneofSample)
      val () = check "oneof uses every alternative"
                 (List.exists (fn n => n = 1) oneofSample
                  andalso List.exists (fn n => n = 100) oneofSample
                  andalso List.exists (fn n => n >= 10 andalso n <= 19) oneofSample)
      val () = check "listOfLen gives exactly that length"
                 (allSeeds (fn w => length (valueOf (C.listOfLen 6 c) 3 w) = 6))
      val () = check "listOfLen never shrinks the length"
                 (allSeeds (fn w => edges (fn (_, k) => length k = 6) 2 5
                                      (treeOf (C.listOfLen 6 c) 3 w)))
      val () = checkIntList "listOfLen of a negative length is empty"
                 ([], valueOf (C.listOfLen ~3 c) 9 s0)
      val () = check "nonEmptyListOf is never empty, nor are its shrinks"
                 (allSeeds (fn w => edges (fn (p, k) => not (null p) andalso not (null k)) 2 5
                                      (treeOf (C.nonEmptyListOf c) 6 w)))
      val () = checkString "nonEmptyListOf shrinks to one smallest element" ("[0]",
                 minimal (C.nonEmptyListOf c) showInts (fn _ => false))
      val t3g = C.tuple3 (C.choose (0, 9), C.choose (10, 19), C.choose (20, 29))
      val () = check "tuple3 keeps each component in its range"
                 (List.all (fn (a, b, d) => a >= 0 andalso a <= 9 andalso b >= 10
                                            andalso b <= 19 andalso d >= 20 andalso d <= 29)
                    (C.sampleN 100 s0 t3g))
      val () = checkString "tuple3 shrinks every component" ("(0, 10, 20)",
                 minimal t3g (S.triple (S.int, S.int, S.int)) (fn _ => false))
      val () = checkString "option shrinks to NONE" ("NONE",
                 minimal (C.option c) (S.option S.int) (fn _ => false))
      val () = checkString "option shrinks inside SOME" ("SOME 7",
                 minimal (C.option c) (S.option S.int)
                   (fn NONE => true | SOME n => n < 7))
      val () = checkString "elements shrinks toward the first" ("20",
                 minimal (C.elements [10, 20, 30, 40]) S.int (fn n => n < 20))
      val () = checkString "bool shrinks to false" ("false",
                 minimal C.bool S.bool (fn _ => false))

      (* ---- argument checks ------------------------------------------- *)
      val () = section "Domain on bad arguments"
      val () = check "choose (5, 1)" (raisesDomain (fn () => C.choose (5, 1)))
      val () = check "charRange (z, a)" (raisesDomain (fn () => C.charRange (#"z", #"a")))
      val () = check "oneof []" (raisesDomain (fn () => C.oneof ([] : int C.gen list)))
      val () = check "elements []" (raisesDomain (fn () => C.elements ([] : int list)))
      val () = check "frequency []"
                 (raisesDomain (fn () => C.frequency ([] : (int * int C.gen) list)))
      val () = check "frequency with total weight 0"
                 (raisesDomain (fn () => C.frequency [(0, c)]))
      val () = check "choice []" (raisesDomain (fn () => C.choice ([] : int C.gen list)))
      val () = check "weighted []"
                 (raisesDomain (fn () => C.weighted ([] : (int * int C.gen) list)))
      val () = check "weighted with total weight 0" (raisesDomain (fn () => C.weighted [(0, c)]))
      val () = check "weighted with a negative weight"
                 (raisesDomain (fn () => C.weighted [(~1, c), (5, c)]))
      val () = check "recursive without leaves"
                 (raisesDomain (fn () => C.recursive ([] : int C.gen list) [c]))
      val () = check "chooseFrom with the origin below lo"
                 (raisesDomain (fn () => C.chooseFrom { lo = 1, hi = 9, origin = 0 }))
      val () = check "chooseFrom with the origin above hi"
                 (raisesDomain (fn () => C.chooseFrom { lo = 1, hi = 9, origin = 10 }))
      val () = check "chooseFrom with lo > hi"
                 (raisesDomain (fn () => C.chooseFrom { lo = 9, hi = 1, origin = 5 }))
      val () = check "realFrom with lo > hi"
                 (raisesDomain (fn () => C.realFrom { lo = 2.0, hi = 1.0, origin = 1.5 }))
      val () = check "realFrom with the origin outside"
                 (raisesDomain (fn () => C.realFrom { lo = 1.0, hi = 2.0, origin = 0.0 }))
      val () = check "realFrom with an infinite bound"
                 (raisesDomain (fn () => C.realFrom { lo = 0.0, hi = Real.posInf, origin = 0.0 }))
      val () = check "realFrom with a NaN bound"
                 (raisesDomain (fn () => C.realFrom { lo = 0.0 / 0.0, hi = 1.0, origin = 0.5 }))
      val () = check "realFrom with a span that overflows"
                 (raisesDomain (fn () =>
                    C.realFrom { lo = ~1.7E308, hi = 1.7E308, origin = 0.0 }))
      val () = check "word64Range with lo > hi"
                 (raisesDomain (fn () => C.word64Range (0w9, 0w1)))
      val () = check "intInfRange with lo > hi" (raisesDomain (fn () => C.intInfRange (9, 1)))
      val () = check "listOfRange with a negative lo"
                 (raisesDomain (fn () => C.listOfRange (~1, 2) c))
      val () = check "listOfRange with lo > hi" (raisesDomain (fn () => C.listOfRange (3, 2) c))
      val () = check "permutation of a negative count"
                 (raisesDomain (fn () => C.permutation ~1))
      val truth = C.forAll c S.int (fn _ => true)
      val () = check "withTests of a negative count" (raisesDomain (fn () => C.withTests ~1 truth))
      val () = check "withMaxSize of a negative size"
                 (raisesDomain (fn () => C.withMaxSize ~1 truth))
      val dc = C.defaultConfig
      fun cfg { numTests, maxSize, maxShrinks, maxDiscard } =
        { seed = #seed dc, numTests = numTests, maxSize = maxSize
        , maxShrinks = maxShrinks, maxDiscard = maxDiscard }
      val () = check "checkWith with a negative numTests"
                 (raisesDomain (fn () => C.checkWith
                    (cfg { numTests = ~1, maxSize = 100, maxShrinks = 10, maxDiscard = 10 }) truth))
      val () = check "checkWith with a negative maxSize"
                 (raisesDomain (fn () => C.checkWith
                    (cfg { numTests = 1, maxSize = ~1, maxShrinks = 10, maxDiscard = 10 }) truth))
      val () = check "checkWith with a negative maxShrinks"
                 (raisesDomain (fn () => C.checkWith
                    (cfg { numTests = 1, maxSize = 100, maxShrinks = ~1, maxDiscard = 10 }) truth))
      val () = check "checkWith with a negative maxDiscard"
                 (raisesDomain (fn () => C.checkWith
                    (cfg { numTests = 1, maxSize = 100, maxShrinks = 10, maxDiscard = ~1 }) truth))

      (* ---- exact forms of checks that check_test.sml makes loosely ---- *)
      val () = section "props, labels and reports, exactly"
      val lt5 = C.forAll c S.int (fn n => n < 5)
      val r1 = C.quickCheck lt5
      (* pinned: the first case at the default seed is 21 *)
      val firstWord = hd (#1 (R.words 1 (R.seed s0)))
      val () = checkInt "the first case of choose (0, 100) at the default seed" (21,
                 valueOf c 1 firstWord)
      val () = checkString "report of a failure"
                 ("*** Failed! Falsifiable (after 1 tests and 3 shrinks):\n\
                  \  counterexample: 5\n  seed: 853C49E6748FEA9B\n", C.report r1)
      val () = checkInt "21 reaches 5 in three steps: 11, 6, 5 (0 and 3 pass)"
                 (3, shrinksOf r1)
      val () = checkString "a non-empty string shrinks to exactly \"a\"" ("\"a\"",
                 ceOf (C.quickCheck (C.forAll C.string S.string (fn s => size s = 0))))
      val () = checkString "tt passes" ("+++ OK, passed 100 tests.\n",
                 C.report (C.quickCheck (C.forAllP c S.int (fn _ => C.tt))))
      val () = checkString "ff fails, and the value shrinks to 0" ("0",
                 ceOf (C.quickCheck (C.forAllP c S.int (fn _ => C.ff))))
      val () = check "bool' true passes"
                 (isPassed (C.quickCheck (C.forAllP c S.int (fn _ => C.bool' true))))
      val () = checkString "bool' false fails" ("0",
                 ceOf (C.quickCheck (C.forAllP c S.int (fn _ => C.bool' false))))
      val () = checkString "label tags every case"
                 ("+++ OK, passed 100 tests.\n  100% every\n",
                  C.report (C.quickCheck (C.forAllP c S.int (fn _ => C.label "every" C.tt))))
      val parity =
        C.forAllP c S.int
          (fn n => C.classify (n mod 2 = 0) "even"
                     (C.classify (n mod 2 <> 0) "odd" (C.bool' (n >= 0))))
      val (evens, odds) =
        case C.quickCheck parity of
            C.Passed { labels, ... } =>
              ( Option.getOpt (Option.map #2 (List.find (fn (l, _) => l = "even") labels), 0)
              , Option.getOpt (Option.map #2 (List.find (fn (l, _) => l = "odd") labels), 0) )
          | _ => (~1, ~1)
      val () = checkInt "every case is even or odd" (100, evens + odds)
      val () = checkString "classify percentages are the label counts"
                 ("+++ OK, passed 100 tests.\n"
                  ^ String.concat
                      (List.map (fn (l, n) => "  " ^ Int.toString n ^ "% " ^ l ^ "\n")
                         (if evens >= odds then [("even", evens), ("odd", odds)]
                          else [("odd", odds), ("even", evens)])),
                  C.report (C.quickCheck parity))
      val threeWay =
        C.quickCheck (C.forAllP (C.choose (1, 3)) S.int
                        (fn n => C.collect ("n=" ^ S.int n) (C.bool' (n >= 1))))
      (* pinned *)
      val () = checkString "collect report"
                 ("+++ OK, passed 100 tests.\n  39% n=2\n  31% n=1\n  30% n=3\n",
                  C.report threeWay)
      val () = checkString "collectWith renders and tallies like collect"
                 (C.report threeWay,
                  C.report (C.quickCheck (C.forAllP (C.choose (1, 3)) S.int
                              (fn n => C.collectWith (fn k => "n=" ^ S.int k) n C.tt))))
      val () = checkString "labels with equal counts are listed by name"
                 ("+++ OK, passed 100 tests.\n  100% a\n  100% b\n  100% c\n",
                  C.report (C.quickCheck (C.forAllP c S.int
                              (fn _ => C.label "c" (C.label "a" (C.label "b" C.tt))))))

      (* ---- failing bridge -------------------------------------------- *)
      val () = section "toTest / toTestWith: a failing property fails its test"
      val () = print "  (the next lines are sml-test reporting the failures)\n"
      val failingOk =
        Test.run
          [ Test.suite "bridged failures"
              [ C.toTest "always false" (C.forAll (C.choose (0, 10)) S.int (fn _ => false))
              , C.toTestWith C.defaultConfig "raises above 20"
                  (C.forAllP c S.int
                     (fn n => if n > 20 then raise Fail "too big"
                              else C.counterexample "checked" C.tt))
              , C.toTestWith C.defaultConfig "nothing but discards"
                  (C.forAllP c S.int (fn _ => C.discard))
              , C.toTestWith C.defaultConfig "passes" truth
              , C.toTestWith C.defaultConfig "fails as expected" (C.expectFailure lt5) ] ]
      val () = check "the suite is reported as failed" (not failingOk)

      (* ---- generators with their own trees --------------------------- *)
      val () = section "fromRose / shrinkWith / word64"
      val fr = C.fromRose (fn size => fn sd =>
                 C.Rose ((size, sd), fn () => [C.Rose ((0, 0w0), fn () => [])]))
      val () = check "fromRose passes the size and a seed drawn from the stream"
                 (allSeeds (fn w => valueOf fr 13 w = (13, hd (#1 (R.words 1 (R.seed w))))))
      val () = check "fromRose keeps the tree it is given"
                 (childRoots (treeOf fr 13 s0) = [(0, 0w0)])
      val () = checkString "a fromRose generator shrinks by its own tree" ("7",
                 minimal (C.fromRose (fn _ => fn sd =>
                            C.roseUnfold (fn n => if n > 7 then [7] else [])
                              (8 + Word64.toInt (sd mod 0w50))))
                   S.int (fn n => n < 5))
      val () = check "tuples of fromRose generators get different seeds"
                 (allSeeds (fn w =>
                    let val g = C.fromRose (fn _ => fn sd => C.Rose (sd, fn () => []))
                        val (a, b) = valueOf (C.tuple2 (g, g)) 5 w
                    in a <> b end))
      val sw = C.shrinkWith (fn n => if n > 3 then [n - 3] else []) c
      val () = check "shrinkWith keeps the values"
                 (allSeeds (fn w => valueOf sw 9 w = valueOf c 9 w))
      val () = check "shrinkWith replaces the tree"
                 (allSeeds (fn w =>
                    let val t = treeOf sw 9 w val x = C.root t
                    in childRoots t = (if x > 3 then [x - 3] else []) end))
      (* 21, 18, 15, 12, 9, 6, and then 3 passes *)
      val () = checkString "shrinkWith drives minimisation" ("6",
                 ceOf (C.quickCheck (C.forAll sw S.int (fn n => n < 5))))
      val () = check "forAllShrink is forAll over shrinkWith"
                 (C.quickCheck (C.forAllShrink c (fn n => if n > 3 then [n - 3] else [])
                                  S.int (fn n => n < 5))
                  = C.quickCheck (C.forAll sw S.int (fn n => n < 5)))
      val () = check "word64 is the raw output word"
                 (allSeeds (fn w => valueOf C.word64 5 w = hd (#1 (R.words 1 (R.seed w)))))
      val () = checkString "word64 shrinks to the smallest failing word" ("0wx1000",
                 minimal C.word64 S.word64 (fn w => w < 0wx1000))
      val () = checkString "word64 shrinks to 0w0" ("0wx0",
                 minimal C.word64 S.word64 (fn _ => false))
      val () = check "word64 candidates are smaller, 0w0 first"
                 (allSeeds (fn w =>
                    let val t = treeOf C.word64 5 w
                    in edges (fn (p, k) => k < p) 2 4 t
                       andalso (C.root t = 0w0 orelse hd (childRoots t) = 0w0) end))

      (* ---- scalars ---------------------------------------------------- *)
      val () = section "words, big integers, character classes"
      val () = check "word8 covers the low and the high half"
                 (let val ws = C.sampleN 200 s0 C.word8
                  in List.exists (fn w => w < 0wx80) ws andalso List.exists (fn w => w >= 0wx80) ws end)
      val () = checkString "word8 shrinks to the boundary" ("10",
                 minimal C.word8 Word8.toString (fn w => w < 0wx10))
      val () = check "word32 is the top half of the output word"
                 (allSeeds (fn w =>
                    Word32.toLargeInt (valueOf C.word32 5 w)
                    = Word64.toLargeInt (Word64.>> (hd (#1 (R.words 1 (R.seed w))), 0w32))))
      val () = checkString "word32 shrinks to the boundary" ("1000",
                 minimal C.word32 Word32.toString (fn w => w < 0wx1000))
      val () = check "word64Range stays in range"
                 (List.all (fn w => w >= 0w100 andalso w <= 0w200)
                    (C.sampleN 300 s0 (C.word64Range (0w100, 0w200))))
      val () = check "word64Range reaches both ends of a small range"
                 (let val ws = C.sampleN 300 s0 (C.word64Range (0w7, 0w9))
                  in List.all (fn w => w >= 0w7 andalso w <= 0w9) ws
                     andalso List.exists (fn w => w = 0w7) ws
                     andalso List.exists (fn w => w = 0w9) ws end)
      val () = check "word64Range of one value"
                 (List.all (fn w => w = 0w42) (C.sampleN 20 s0 (C.word64Range (0w42, 0w42))))
      val maxW = Word64.notb 0w0
      val () = check "word64Range over every word is the raw draw"
                 (allSeeds (fn w => valueOf (C.word64Range (0w0, maxW)) 5 w = valueOf C.word64 5 w))
      val () = check "word64Range at the top of the word range"
                 (List.all (fn w => w >= maxW - 0w3)
                    (C.sampleN 100 s0 (C.word64Range (maxW - 0w3, maxW))))
      val () = checkString "word64Range shrinks toward lo, to the boundary" ("0wx96",
                 minimal (C.word64Range (0w100, 0w200)) S.word64 (fn w => w < 0w150))
      val () = checkString "word64Range shrinks to lo" ("0wx64",
                 minimal (C.word64Range (0w100, 0w200)) S.word64 (fn _ => false))
      val () = check "word64Range candidates stay in range"
                 (allSeeds (fn w => edges (fn (p, k) => k >= 0w100 andalso k < p) 3 4
                                      (treeOf (C.word64Range (0w100, 0w200)) 5 w)))
      val big = IntInf.pow (10, 30)
      val bigGen = C.intInfRange (~ big, big)
      val bigSample = C.sampleN 300 s0 bigGen
      val () = check "intInfRange stays in a 100-bit range"
                 (List.all (fn n => n >= ~ big andalso n <= big) bigSample)
      val () = check "intInfRange uses the width of the range"
                 (List.exists (fn n => IntInf.abs n > IntInf.pow (2, 64)) bigSample
                  andalso List.exists (fn n => n < 0) bigSample
                  andalso List.exists (fn n => n > 0) bigSample)
      val () = check "intInfRange of one value"
                 (List.all (fn n => n = big) (C.sampleN 20 s0 (C.intInfRange (big, big))))
      val () = check "intInfRange reaches both ends of a small range"
                 (let val ns = C.sampleN 300 s0 (C.intInfRange (~1, 1))
                  in List.all (fn n => n >= ~1 andalso n <= 1) ns
                     andalso List.exists (fn n => n = ~1) ns
                     andalso List.exists (fn n => n = 0) ns
                     andalso List.exists (fn n => n = 1) ns end)
      val () = checkString "intInfRange shrinks to a boundary past 64 bits"
                 ("12345678901234567890123",
                  minimal bigGen IntInf.toString (fn n => n < 12345678901234567890123))
      val () = checkString "intInfRange shrinks to 0 when it is in range" ("0",
                 minimal bigGen IntInf.toString (fn _ => false))
      val () = checkString "a negative range shrinks to the bound nearest 0" ("~5",
                 minimal (C.intInfRange (~ big, ~5)) IntInf.toString (fn _ => false))
      val () = checkString "a positive range shrinks to the bound nearest 0" ("5",
                 minimal (C.intInfRange (5, big)) IntInf.toString (fn _ => false))
      val () = check "intInfRange candidates stay in range and get nearer the origin"
                 (allSeeds (fn w =>
                    edges (fn (p, k) => k >= ~ big andalso k <= ~5 andalso k > p) 3 4
                      (treeOf (C.intInfRange (~ big, ~5)) 5 w)))
      fun classOk name g p first =
        ( check (name ^ " yields only its class") (List.all p (C.sampleN 300 s0 g))
        ; checkString (name ^ " shrinks to its first character") (S.char first,
            minimal g S.char (fn _ => false)) )
      val () = classOk "digit" C.digit Char.isDigit #"0"
      val () = classOk "lower" C.lower Char.isLower #"a"
      val () = classOk "upper" C.upper Char.isUpper #"A"
      val () = classOk "alpha" C.alpha Char.isAlpha #"a"
      val () = classOk "alphaNum" C.alphaNum Char.isAlphaNum #"a"
      val () = classOk "ascii" C.ascii (fn ch => Char.ord ch < 128) #"a"
      val () = classOk "byteChar" C.byteChar (fn _ => true) #"a"
      fun distinctCount xs =
        length (List.foldl (fn (x, acc) => if List.exists (fn y => y = x) acc then acc
                                           else x :: acc) [] xs)
      val () = checkInt "digit reaches all ten digits" (10, distinctCount (C.sampleN 300 s0 C.digit))
      val () = checkInt "alpha reaches all 52 letters" (52, distinctCount (C.sampleN 2000 s0 C.alpha))
      val () = check "alpha includes upper case, alphaNum includes digits"
                 (List.exists Char.isUpper (C.sampleN 300 s0 C.alpha)
                  andalso List.exists Char.isDigit (C.sampleN 300 s0 C.alphaNum))
      val () = check "ascii reaches control characters, byteChar the high half"
                 (List.exists (fn ch => Char.ord ch < 32) (C.sampleN 300 s0 C.ascii)
                  andalso List.exists (fn ch => Char.ord ch > 127) (C.sampleN 300 s0 C.byteChar))
      val () = checkString "an upper-case letter shrinks to A among alphaNum" ("\"A\"",
                 minimal (C.stringOf C.alphaNum) S.string (List.all Char.isLower o explode))

      (* ---- unicode ---------------------------------------------------- *)
      val () = section "codePoint / utf8String"
      val cps = C.sampleN 2000 s0 C.codePoint
      val () = check "codePoint is a scalar value"
                 (List.all (fn n => n >= 0 andalso n <= 1114111
                                    andalso not (n >= 55296 andalso n <= 57343)) cps)
      val () = check "codePoint reaches all four UTF-8 lengths"
                 (List.exists (fn n => n < 128) cps
                  andalso List.exists (fn n => n >= 128 andalso n < 2048) cps
                  andalso List.exists (fn n => n >= 2048 andalso n < 65536) cps
                  andalso List.exists (fn n => n >= 65536) cps)
      val () = check "codePoint reaches both sides of the surrogate gap"
                 (List.exists (fn n => n >= 2048 andalso n < 55296) cps
                  andalso List.exists (fn n => n > 57343 andalso n < 65536) cps)
      val () = check "codePoint candidates are scalar values"
                 (allSeeds (fn w =>
                    edges (fn (_, k) => k >= 0 andalso k <= 1114111
                                        andalso not (k >= 55296 andalso k <= 57343)) 3 4
                      (treeOf C.codePoint 5 w)))
      val () = checkString "codePoint shrinks to a" ("97", minimal C.codePoint S.int (fn _ => false))
      val () = checkString "codePoint shrinks to the first non-ASCII value" ("128",
                 minimal C.codePoint S.int (fn n => n < 128))
      val () = checkString "codePoint shrinks to the first astral value" ("65536",
                 minimal C.codePoint S.int (fn n => n < 65536))
      val () = check "utf8String decodes strictly, and so does every shrink"
                 (allSeeds (fn w =>
                    let val t = treeOf C.utf8String 12 w
                    in Option.isSome (decodeUtf8 (C.root t))
                       andalso edges (fn (_, k) => Option.isSome (decodeUtf8 k)) 2 6 t end))
      val () = check "utf8String has at most `size` code points"
                 (allSeeds (fn w =>
                    case decodeUtf8 (valueOf C.utf8String 12 w) of
                        SOME ps => length ps <= 12 | NONE => false))
      val () = check "utf8String holds the code points codePoint draws"
                 (allSeeds (fn w =>
                    decodeUtf8 (valueOf C.utf8String 12 w)
                    = SOME (valueOf (C.sized (fn n => C.listOfRange (0, n) C.codePoint)) 12 w)))
      (* the UTF-8 forms of U+0080, U+0800 and U+10000 *)
      fun bytesBelow k s = List.all (fn ch => Char.ord ch < k) (explode s)
      val () = checkString "the smallest two-byte string is C2 80" ("\"\\194\\128\"",
                 minimal C.utf8String S.string (bytesBelow 128))
      val () = checkString "the smallest three-byte string is E0 A0 80" ("\"\\224\\160\\128\"",
                 minimal C.utf8String S.string (bytesBelow 224))
      val () = checkString "the smallest four-byte string is F0 90 80 80"
                 ("\"\\240\\144\\128\\128\"",
                  minimal C.utf8String S.string (bytesBelow 240))
      val () = checkString "utf8String shrinks to the empty string" ("\"\"",
                 minimal C.utf8String S.string (fn _ => false))
      val () = check "the decoder used here rejects malformed input"
                 (List.all (fn s => decodeUtf8 s = NONE)
                    ["\128", "\192\128", "\224\128\128", "\237\160\128", "\240\128\128\128",
                     "\244\144\128\128", "\226\130"]
                  andalso decodeUtf8 "$\194\162\226\130\172\240\144\141\136"
                          = SOME [36, 162, 8364, 66376])

      (* ---- bytes ------------------------------------------------------ *)
      val () = section "bytes / bytesOfLen"
      fun byteList v = List.map Word8.toInt (Word8Vector.foldr (op ::) [] v)
      val () = check "bytes has at most `size` bytes"
                 (allSeeds (fn w => Word8Vector.length (valueOf C.bytes 9 w) <= 9))
      val () = check "bytes holds the bytes word8 draws"
                 (allSeeds (fn w =>
                    byteList (valueOf C.bytes 9 w)
                    = List.map Word8.toInt (valueOf (C.listOf C.word8) 9 w)))
      val () = checkString "bytes shrinks to the shortest failing vector of zeros" ("[0, 0, 0]",
                 minimal C.bytes (showInts o byteList) (fn v => Word8Vector.length v < 3))
      val () = check "bytesOfLen gives exactly that length, and keeps it"
                 (allSeeds (fn w =>
                    edges (fn (p, k) => Word8Vector.length p = 5 andalso Word8Vector.length k = 5)
                      2 4 (treeOf (C.bytesOfLen 5) 2 w)))
      val () = checkInt "bytesOfLen of a negative length is empty"
                 (0, Word8Vector.length (valueOf (C.bytesOfLen ~2) 9 s0))

      (* ---- origins ---------------------------------------------------- *)
      val () = section "chooseFrom / realFrom"
      val () = check "chooseFrom draws what choose draws"
                 (allSeeds (fn w => valueOf (C.chooseFrom { lo = ~100, hi = ~1, origin = ~1 }) 5 w
                                    = valueOf (C.choose (~100, ~1)) 5 w))
      fun sameTree eq d (a, b) =
        eq (C.root a, C.root b)
        andalso (d = 0 orelse
                 let val (ca, cb) = (C.children a, C.children b)
                 in length ca = length cb andalso ListPair.all (sameTree eq (d - 1)) (ca, cb) end)
      val () = check "with the origin choose uses, chooseFrom has the same tree"
                 (allSeeds (fn w =>
                    sameTree (op =) 3
                      (treeOf (C.chooseFrom { lo = ~50, hi = 1000, origin = 0 }) 5 w,
                       treeOf (C.choose (~50, 1000)) 5 w)
                    andalso sameTree (op =) 3
                      (treeOf (C.chooseFrom { lo = 7, hi = 90, origin = 7 }) 5 w,
                       treeOf (C.choose (7, 90)) 5 w)))
      val () = checkString "choose (~100, ~1) shrinks to the bound farthest from 0" ("~100",
                 minimal (C.choose (~100, ~1)) S.int (fn n => n > ~40))
      val () = checkString "chooseFrom shrinks toward its origin, to the boundary" ("~40",
                 minimal (C.chooseFrom { lo = ~100, hi = ~1, origin = ~1 }) S.int (fn n => n > ~40))
      val () = checkString "chooseFrom shrinks to an origin inside the range" ("50",
                 minimal (C.chooseFrom { lo = 0, hi = 100, origin = 50 }) S.int (fn _ => false))
      val () = check "chooseFrom candidates lie between the origin and the value"
                 (allSeeds (fn w =>
                    edges (fn (p, k) => k <> p andalso Int.min (p, 50) <= k
                                        andalso k <= Int.max (p, 50)) 3 5
                      (treeOf (C.chooseFrom { lo = 0, hi = 100, origin = 50 }) 5 w)))
      (* value - origin does not fit in 32 bits here *)
      val wide = { lo = ~2000000000, hi = 2000000000, origin = 2000000000 }
      val () = check "chooseFrom over a range wider than Int.maxInt"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.chooseFrom wide) 5 w
                    in edges (fn (p, k) => k > p andalso k <= 2000000000) 3 4 t
                       andalso (C.root t = 2000000000
                                orelse hd (childRoots t) = 2000000000) end))
      val unit100 = { lo = 0.0, hi = 100.0, origin = 0.0 }
      val () = check "realFrom draws what realRange draws"
                 (allSeeds (fn w => Real.== (valueOf (C.realFrom unit100) 5 w,
                                             valueOf (C.realRange (0.0, 100.0)) 5 w)))
      val () = checkString "realRange stops at the first failing draw, or its bound"
                 ("44.6893201196607",   (* pinned *)
                  minimal (C.realRange (0.0, 100.0)) S.real (fn r => r < 37.5))
      val () = checkString "realFrom closes in on the boundary" ("37.5",
                 minimal (C.realFrom unit100) S.real (fn r => r < 37.5))
      val () = checkString "realFrom shrinks to its origin" ("2.5",
                 minimal (C.realFrom { lo = 1.0, hi = 9.0, origin = 2.5 }) S.real (fn _ => false))
      val () = check "realFrom offers the origin, then the integer part"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.realFrom unit100) 5 w
                        val x = C.root t
                    in case childRoots t of
                           a :: b :: _ =>
                             Real.== (a, 0.0)
                             andalso (x < 1.0 orelse Real.== (b, Real.realTrunc x))
                         | _ => false
                    end))
      val () = check "realFrom candidates stay in range, strictly nearer the origin"
                 (allSeeds (fn w =>
                    edges (fn (p, k) => k >= 1.0 andalso k <= 9.0
                                        andalso Real.abs (k - 2.5) < Real.abs (p - 2.5)) 3 5
                      (treeOf (C.realFrom { lo = 1.0, hi = 9.0, origin = 2.5 }) 5 w)))

      (* ---- choice ----------------------------------------------------- *)
      val () = section "choice / weighted / either"
      val lowHigh = [C.choose (0, 9), C.choose (1000, 2000)]
      val () = check "choice draws what oneof draws"
                 (allSeeds (fn w => valueOf (C.choice lowHigh) 5 w = valueOf (C.oneof lowHigh) 5 w))
      val () = check "oneof never leaves the alternative it drew"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.oneof lowHigh) 5 w
                    in C.root t < 1000 orelse edges (fn (_, k) => k >= 1000) 4 4 t end))
      val () = check "choice offers a value of the earlier alternative first"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.choice lowHigh) 5 w
                    in C.root t < 1000 orelse hd (childRoots t) < 10 end))
      val () = checkString "choice also shrinks to an earlier alternative" ("5",
                 minimal (C.choice lowHigh) S.int (fn n => n < 5))
      val () = checkString "choice keeps the alternative when the earlier ones pass" ("1000",
                 minimal (C.choice lowHigh) S.int (fn n => n < 500))
      val wl = [(1, C.pure 0), (0, C.pure 7), (5, C.choose (10, 19)), (2, C.choose (500, 600))]
      val () = check "weighted draws what frequency draws"
                 (allSeeds (fn w => valueOf (C.weighted wl) 5 w = valueOf (C.frequency wl) 5 w))
      val () = check "weighted never shrinks to an alternative of weight 0"
                 (allSeeds (fn w => edges (fn (_, k) => k <> 7) 3 6 (treeOf (C.weighted wl) 5 w)))
      val () = checkString "weighted shrinks to an earlier alternative" ("10",
                 minimal (C.weighted wl) S.int (fn n => n < 1))
      val () = checkString "frequency does not" ("500",
                 minimal (C.frequency [(1, C.pure 0), (2, C.choose (500, 600))]) S.int
                   (fn n => n < 1 orelse n > 600))
      val () = check "weighted follows the weights (5 of 8 against 1 of 8)"
                 (let val ws = C.sampleN 800 s0 (C.weighted wl)
                      fun count p = length (List.filter p ws)
                  in count (fn n => n >= 10 andalso n <= 19) > 3 * count (fn n => n = 0)
                     andalso count (fn n => n = 0) > 0 end)
      fun showEither (C.Left n) = "Left " ^ S.int n
        | showEither (C.Right b) = "Right " ^ S.bool b
      val eg = C.either (c, C.bool)
      val () = check "either yields both sides"
                 (let val es = C.sampleN 100 s0 eg
                  in List.exists (fn C.Left _ => true | _ => false) es
                     andalso List.exists (fn C.Right _ => true | _ => false) es end)
      val () = checkString "a Right shrinks within Right when Left passes" ("Right false",
                 minimal eg showEither (fn C.Left _ => true | C.Right _ => false))
      val () = checkString "either shrinks to Left" ("Left 0", minimal eg showEither (fn _ => false))

      (* ---- chunked lists ---------------------------------------------- *)
      val () = section "listOfRange and chunked shrinking"
      val () = check "listOfRange keeps the length in range at any size"
                 (allSeeds (fn w =>
                    let val n = length (valueOf (C.listOfRange (3, 8) c) 0 w)
                    in n >= 3 andalso n <= 8 end))
      val () = check "listOfRange never shrinks below lo"
                 (allSeeds (fn w => edges (fn (_, k) => length k >= 3) 3 6
                                      (treeOf (C.listOfRange (3, 8) c) 5 w)))
      val () = checkString "listOfRange shrinks to lo smallest elements" ("[0, 0, 0]",
                 minimal (C.listOfRange (3, 50) c) showInts (fn _ => false))
      val () = check "listOfRange (0, size) draws what listOf draws"
                 (allSeeds (fn w =>
                    valueOf (C.sized (fn n => C.listOfRange (0, n) c)) 30 w
                    = valueOf (C.listOf c) 30 w))
      val fixed8 = C.listOfRange (8, 8) (C.noShrink c)
      val () = check "a list that cannot get shorter and has no element shrinks has none"
                 (allSeeds (fn w => null (C.children (treeOf fixed8 5 w))))
      (* 8 leaves: remove all 8, each run of 4, each run of 2, each single one *)
      val eight = treeOf (C.listOfRange (0, 8) (C.noShrink (C.choose (1, 9)))) 5
      val () = check "removal order: everything, halves, quarters, singles"
                 (allSeeds (fn w =>
                    let val t = eight w
                        val xs = C.root t
                        val n = length xs
                        fun without (off, k) = List.take (xs, off) @ List.drop (xs, off + k)
                        fun sizes k = if k <= 0 then [] else k :: sizes (k div 2)
                        val expected =
                          List.concat
                            (List.map (fn k => List.tabulate (n div k, fn j => without (j * k, k)))
                               (sizes n))
                    in childRoots t = expected end))
      val () = checkString "listOf drops one element at a time (pinned: 9 steps)"
                 ("*** Failed! Falsifiable (after 3 tests and 9 shrinks):\n\
                  \  counterexample: [1, 0]\n  seed: 853C49E6748FEA9B\n",
                  C.report (C.quickCheck (C.forAll (C.listOf c) showInts sorted)))
      (* the same list from both generators: one step per element with listOf,
         a single step here *)
      fun stepsToEmpty g w =
        case C.checkWith { seed = w, numTests = 1, maxSize = 40, maxShrinks = 10000
                         , maxDiscard = 0 } (C.forAll g showInts (fn _ => false)) of
            C.Failure { shrinks, counterexample = "[]", ... } => shrinks
          | _ => ~1
      val chunked = C.sized (fn n => C.listOfRange (0, n) c)
      (* the list of the single case run from seed w *)
      fun firstCase w = valueOf (C.listOf c) 40 (hd (#1 (R.words 1 (R.seed w))))
      val () = check "emptying a list: listOf takes one step per element"
                 (allSeeds (fn w => stepsToEmpty (C.listOf c) w = length (firstCase w)))
      val () = check "emptying a list: one step when removals are chunked"
                 (allSeeds (fn w =>
                    stepsToEmpty chunked w = (if null (firstCase w) then 0 else 1)))
      fun stepsTo3 g w =
        case C.checkWith { seed = w, numTests = 1, maxSize = 40, maxShrinks = 10000
                         , maxDiscard = 0 } (C.forAll g showInts (fn xs => length xs < 3)) of
            C.Failure { shrinks, counterexample = "[0, 0, 0]", ... } => shrinks
          | C.Success _ => 0
          | _ => ~1
      val () = check "both reach [0, 0, 0]; chunked removal never takes more steps"
                 (allSeeds (fn w =>
                    let val (a, b) = (stepsTo3 (C.listOf c) w, stepsTo3 chunked w)
                    in a >= 0 andalso b >= 0 andalso b <= a end))

      (* ---- collections ------------------------------------------------ *)
      val () = section "sublist / shuffle / permutation"
      val twenty = List.tabulate (20, fn i => i)
      val () = check "sublist is a subsequence, and so is every shrink of one"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.sublist twenty) 5 w
                    in isSubsequence (C.root t, twenty)
                       andalso edges (fn (p, k) => isSubsequence (k, p) andalso length k < length p)
                             3 5 t end))
      val () = check "sublist keeps some elements and drops some"
                 (List.exists (fn xs => not (null xs) andalso length xs < 20)
                    (C.sampleN 20 s0 (C.sublist twenty)))
      val () = check "sublist keeps about half"
                 (let val total = sum (List.map length (C.sampleN 200 s0 (C.sublist twenty)))
                  in total > 1600 andalso total < 2400 end)
      val () = checkIntList "sublist []" ([], valueOf (C.sublist []) 5 s0)
      val () = checkString "sublist shrinks to the one element that matters" ("[13]",
                 minimal (C.sublist twenty) showInts (not o List.exists (fn x => x = 13)))
      val () = checkString "sublist shrinks to []" ("[]",
                 minimal (C.sublist twenty) showInts (fn _ => false))
      val six = List.tabulate (6, fn i => i)
      val () = check "permutation is the PRNG's shuffle of 0..n-1"
                 (allSeeds (fn w => valueOf (C.permutation 6) 5 w = #1 (R.shuffle six (R.seed w))))
      fun fixedPoints xs = length (List.filter (fn (i, x) => i = x) (ListPair.zip (six, xs)))
      val () = check "every candidate is a permutation with more elements in place"
                 (allSeeds (fn w =>
                    edges (fn (p, k) => sortInts k = six andalso fixedPoints k > fixedPoints p)
                      6 6 (treeOf (C.permutation 6) 5 w)))
      val () = check "the identity is offered first and has no shrinks"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.permutation 6) 5 w
                    in if C.root t = six then null (C.children t)
                       else (case C.children t of
                                 k :: _ => C.root k = six andalso null (C.children k)
                               | [] => false)
                    end))
      val () = check "permutation reaches many orders"
                 (distinctCount (C.sampleN 200 s0 (C.permutation 4)) = 24)
      val () = checkIntList "permutation 0" ([], valueOf (C.permutation 0) 5 s0)
      val () = checkIntList "permutation 1" ([0], valueOf (C.permutation 1) 5 s0)
      val () = checkString "permutation shrinks to the identity" ("[0, 1, 2, 3, 4, 5]",
                 minimal (C.permutation 6) showInts (fn _ => false))
      val names = ["a", "b", "c", "d", "e"]
      val () = check "shuffle reorders by the permutation drawn"
                 (allSeeds (fn w =>
                    valueOf (C.shuffle names) 5 w
                    = List.map (fn i => List.nth (names, i)) (valueOf (C.permutation 5) 5 w)))
      val () = checkString "shuffle shrinks toward the order given" ("[1, 2, 3, 4, 5, 6]",
                 minimal (C.shuffle [1, 2, 3, 4, 5, 6]) showInts (fn _ => false))
      (* only the swap that matters is left *)
      val () = checkString "shuffle keeps the one swap the failure needs" ("[4, 2, 3, 1, 5, 6]",
                 minimal (C.shuffle [1, 2, 3, 4, 5, 6]) showInts (fn xs => hd xs <> 4))
      val () = checkString "an unsorted permutation shrinks to one swap of neighbours or not"
                 ("[0, 1, 4, 3, 2, 5]",   (* pinned: any single swap is minimal *)
                  minimal (C.permutation 6) showInts sorted)

      val () = section "uniqueListOf / assocList / vector / array / tuples"
      val small = C.choose (0, 5)
      val () = check "uniqueListOf has no repeats, in any candidate"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.uniqueListOf (op =) small) 30 w
                    in distinctInts (C.root t) andalso edges (fn (_, k) => distinctInts k) 3 6 t end))
      val () = check "uniqueListOf keeps the first of each repeated value, in order"
                 (allSeeds (fn w =>
                    let fun firsts ([], _) = []
                          | firsts (x :: xs, seen) =
                              if List.exists (fn y => y = (x : int)) seen then firsts (xs, seen)
                              else x :: firsts (xs, x :: seen)
                    in valueOf (C.uniqueListOf (op =) small) 30 w
                       = firsts (valueOf (C.listOf small) 30 w, []) end))
      val () = check "uniqueListOf uses the equality it is given"
                 (allSeeds (fn w =>
                    length (valueOf (C.uniqueListOf (fn (a, b) => a mod 2 = b mod 2) c) 30 w) <= 2))
      val () = checkString "uniqueListOf shrinks to the smallest distinct values"
                 ("[0, 1, 2, 3]",   (* pinned order *)
                  minimal (C.uniqueListOf (op =) (C.choose (0, 20))) showInts
                    (fn xs => length xs < 4))
      val () = checkString "uniqueListOf shrinks to []" ("[]",
                 minimal (C.uniqueListOf (op =) small) showInts (fn _ => false))
      val ag = C.assocList (C.choose (0, 9), C.bool)
      val () = check "assocList keys are distinct, in any candidate"
                 (allSeeds (fn w =>
                    let val t = treeOf ag 30 w
                    in distinctInts (List.map #1 (C.root t))
                       andalso edges (fn (_, k) => distinctInts (List.map #1 k)) 3 6 t end))
      val () = check "assocList can use every key" (
                 List.exists (fn kv => length kv = 10) (C.sampleN 50 s0 ag))
      val () = checkString "assocList shrinks keys apart and values down"
                 ("[(0, false), (1, false), (2, false)]",   (* pinned order *)
                  minimal ag (S.list (S.pair (S.int, S.bool))) (fn kv => length kv < 3))
      val () = check "vector holds what listOf draws"
                 (allSeeds (fn w =>
                    Vector.foldr (op ::) [] (valueOf (C.vector c) 9 w) = valueOf (C.listOf c) 9 w))
      val () = checkString "vector shrinks like a list" ("#[0, 0]",
                 minimal (C.vector c) (S.vector S.int) (fn v => Vector.length v < 2))
      val () = check "array holds what listOf draws"
                 (allSeeds (fn w =>
                    Array.foldr (op ::) [] (valueOf (C.array c) 9 w) = valueOf (C.listOf c) 9 w))
      val () = checkString "array shrinks like a list" ("[0]",
                 minimal (C.array c) (fn a => showInts (Array.foldr (op ::) [] a))
                   (fn a => Array.length a < 1))
      fun r k = C.choose (k * 10, k * 10 + 9)
      fun inR k n = n >= k * 10 andalso n <= k * 10 + 9
      val () = check "tuple4 keeps each component in its range"
                 (List.all (fn (a, b, d, e) => inR 0 a andalso inR 1 b andalso inR 2 d andalso inR 3 e)
                    (C.sampleN 100 s0 (C.tuple4 (r 0, r 1, r 2, r 3))))
      val () = checkString "tuple4 shrinks every component" ("[0, 10, 20, 30]",
                 minimal (C.tuple4 (r 0, r 1, r 2, r 3))
                   (fn (a, b, d, e) => showInts [a, b, d, e]) (fn _ => false))
      val () = check "tuple5 keeps each component in its range"
                 (List.all (fn (a, b, d, e, f) =>
                              inR 0 a andalso inR 1 b andalso inR 2 d andalso inR 3 e andalso inR 4 f)
                    (C.sampleN 100 s0 (C.tuple5 (r 0, r 1, r 2, r 3, r 4))))
      val () = checkString "tuple5 shrinks every component" ("[0, 10, 20, 30, 40]",
                 minimal (C.tuple5 (r 0, r 1, r 2, r 3, r 4))
                   (fn (a, b, d, e, f) => showInts [a, b, d, e, f]) (fn _ => false))
      val () = check "tuple6 keeps each component in its range"
                 (List.all (fn (a, b, d, e, f, g) =>
                              inR 0 a andalso inR 1 b andalso inR 2 d andalso inR 3 e
                              andalso inR 4 f andalso inR 5 g)
                    (C.sampleN 100 s0 (C.tuple6 (r 0, r 1, r 2, r 3, r 4, r 5))))
      val () = checkString "tuple6 shrinks every component" ("[0, 10, 20, 30, 40, 50]",
                 minimal (C.tuple6 (r 0, r 1, r 2, r 3, r 4, r 5))
                   (fn (a, b, d, e, f, g) => showInts [a, b, d, e, f, g]) (fn _ => false))
      val () = check "tuple components are drawn independently"
                 (List.exists (fn (a, b, d, e) => a <> b orelse b <> d orelse d <> e)
                    (C.sampleN 20 s0 (C.tuple4 (c, c, c, c))))

      (* ---- recursive -------------------------------------------------- *)
      val () = section "recursive / delay"
      val eg' = genExpr ()
      val () = check "only leaves at size 0 and 1"
                 (allSeeds (fn w => depth (valueOf eg' 0 w) = 0 andalso depth (valueOf eg' 1 w) = 0))
      (* nodes at sizes 100, 50, 25, 12, 6 and 3; size 1 is a leaf *)
      val () = check "the size halves at every node, so depth is at most 6 at size 100"
                 (allSeeds (fn w => depth (valueOf eg' 100 w) <= 6))
      val () = check "larger sizes do nest"
                 (List.exists (fn w => depth (valueOf eg' 100 w) >= 3) seeds)
      val () = check "every candidate of a tree is no deeper than the size allows"
                 (allSeeds (fn w => edges (fn (_, k) => depth k <= 6) 3 5 (treeOf eg' 100 w)))
      val () = checkString "a tree shrinks to the smallest leaf" ("Lit 0",
                 minimal eg' showExpr (fn _ => false))
      val () = checkString "a nested tree shrinks to the shallowest nesting that fails"
                 ("Neg (Lit 0)", minimal eg' showExpr (fn e => depth e < 1))
      val () = check "recursive with no node alternatives is a choice of leaves"
                 (allSeeds (fn w =>
                    valueOf (C.recursive [C.pure 1, C.pure 2] []) 50 w
                    = valueOf (C.choice [C.pure 1, C.pure 2]) 50 w))

      (* ---- printers --------------------------------------------------- *)
      val () = section "Show"
      val () = checkStringList "int" (["0", "42", "~5"], List.map S.int [0, 42, ~5])
      val () = checkStringList "bool" (["true", "false"], List.map S.bool [true, false])
      val () = checkString "unit" ("()", S.unit ())
      val () = checkStringList "char" (["#\"a\"", "#\"\\n\"", "#\"\\\"\"", "#\"\\^A\""],
                 List.map S.char [#"a", #"\n", #"\"", #"\001"])
      val () = checkStringList "string" (["\"\"", "\"a b\"", "\"q\\\"\\\\\\n\\t\""],
                 List.map S.string ["", "a b", "q\"\\\n\t"])
      val () = check "a shown string reads back as itself"
                 (allSeeds (fn w =>
                    let val s = String.implode (valueOf (C.listOf C.byteChar) 20 w)
                        val shown = S.string s
                    in String.fromString (String.substring (shown, 1, size shown - 2)) = SOME s
                       orelse (s = "" andalso shown = "\"\"") end))
      val () = checkStringList "word64" (["0wx0", "0wx1F", "0wxFFFFFFFFFFFFFFFF"],
                 List.map S.word64 [0w0, 0w31, Word64.notb 0w0])
      val () = checkStringList "real"
                 (["0", "0.5", "30", "~2.25", "0.1", "123456.789", "10000000000", "0.001"],
                  List.map S.real [0.0, 0.5, 30.0, ~2.25, 0.1, 123456.789, 1E10, 0.001])
      val () = checkStringList "real: nan and the infinities" (["nan", "inf", "~inf"],
                 List.map S.real [0.0 / 0.0, Real.posInf, Real.negInf])
      val () = check "a shown real reads back equal"
                 (List.all (fn x => case Real.fromString (S.real x) of
                                        SOME y => Real.== (x, y) | NONE => false)
                    (C.sampleN 200 s0 (C.realRange (~1000.0, 1000.0))))
      val () = checkStringList "list" (["[]", "[1]", "[1, 2, ~3]"],
                 List.map (S.list S.int) [[], [1], [1, 2, ~3]])
      val () = checkStringList "vector" (["#[]", "#[true, false]"],
                 List.map (S.vector S.bool) [Vector.fromList [], Vector.fromList [true, false]])
      val () = checkStringList "option" (["NONE", "SOME 1", "SOME ~1"],
                 List.map (S.option S.int) [NONE, SOME 1, SOME ~1])
      val () = checkStringList "option: an argument with a space is parenthesised unless bracketed"
                 (["SOME (SOME 1)", "SOME NONE", "SOME [1, 2]", "SOME (1, true)", "SOME \"a b\""],
                  [ S.option (S.option S.int) (SOME (SOME 1))
                  , S.option (S.option S.int) (SOME NONE)
                  , S.option (S.list S.int) (SOME [1, 2])
                  , S.option (S.pair (S.int, S.bool)) (SOME (1, true))
                  , S.option S.string (SOME "a b") ])
      val () = checkString "pair" ("(1, \"x\")", S.pair (S.int, S.string) (1, "x"))
      val () = checkString "triple" ("(1, true, #\"c\")",
                 S.triple (S.int, S.bool, S.char) (1, true, #"c"))
      val () = checkStringList "record" (["{}", "{x = 1}", "{x = 1, y = [2]}"],
                 List.map S.record [[], [("x", "1")], [("x", S.int 1), ("y", S.list S.int [2])]])

      (* ---- configurable runs ------------------------------------------ *)
      val () = section "checkWith / defaultConfig / toResult"
      val () = check "defaultConfig"
                 (#seed dc = C.defaultSeed andalso #numTests dc = C.defaultNumTests
                  andalso #maxSize dc = C.defaultMaxSize andalso #maxSize dc = 100
                  andalso #maxShrinks dc = 10000 andalso #maxDiscard dc = 1000)
      val listProp = C.forAll (C.listOf (C.choose (0, 1000))) showInts (List.all (fn x => x <= 5))
      val sumProp = C.forAll (C.listOf c) showInts (fn xs => sum xs < 100)
      val () = check "checkWith defaultConfig runs the cases quickCheck runs"
                 (List.all (fn p => C.toResult (run' p) = C.quickCheck p)
                    [lt5, truth, parity, listProp, sumProp,
                     C.forAllShrink c dec S.int (fn n => n < 5),
                     C.forAll (C.filter (fn _ => false) c) S.int (fn _ => true)])
      val () = check "and the same at other seeds and counts"
                 (List.all (fn w =>
                    List.all (fn n =>
                      C.toResult (C.checkWith { seed = w, numTests = n, maxSize = 100
                                              , maxShrinks = 10000, maxDiscard = 1000 } sumProp)
                      = C.check { seed = w, numTests = n } sumProp) [0, 1, 7, 60])
                    (take (seeds, 10)))
      val () = checkString "reportOutcome of a pass is report's text"
                 (C.report (C.quickCheck parity), C.reportOutcome (run' parity))
      val () = check "isSuccess" (C.isSuccess (run' truth) andalso not (C.isSuccess (run' lt5)))
      fun sizesOf config =
        case C.checkWith config (C.forAllP C.getSize S.int (fn n => C.label (S.int n) C.tt)) of
            C.Success { labels, ... } => List.map #1 labels
          | _ => ["?"]
      fun cfgN (n, m) = cfg { numTests = n, maxSize = m, maxShrinks = 100, maxDiscard = 100 }
      val () = checkStringList "sizes run from 1 to maxSize" (["1", "3", "5", "7", "9"],
                 sizesOf (cfgN (5, 9)))
      val () = checkStringList "a single case runs at maxSize" (["9"], sizesOf (cfgN (1, 9)))
      val () = checkStringList "maxSize 0" (["0"], sizesOf (cfgN (6, 0)))
      val () = checkStringList "maxSize 1" (["1"], sizesOf (cfgN (6, 1)))
      val () = checkStringList "more cases than sizes" (["1", "2"], sizesOf (cfgN (50, 2)))
      val () = check "check uses sizes 1 to 100 (1, 34, 67, 100 over four cases)"
                 (case C.check { seed = s0, numTests = 4 }
                         (C.forAllP C.getSize S.int (fn n => C.label (S.int n) C.tt)) of
                      C.Passed { tests = 4, labels } =>
                        List.map #1 labels = ["1", "100", "34", "67"]
                    | _ => false)
      val () = check "numTests cases are run"
                 (case C.checkWith (cfgN (250, 30)) truth of
                      C.Success { tests = 250, discarded = 0, ... } => true | _ => false)
      val () = check "zero cases is a success"
                 (case C.checkWith (cfgN (0, 30)) lt5 of
                      C.Success { tests = 0, ... } => true | _ => false)

      val () = section "shrink limit"
      fun limited m p =
        case C.checkWith (cfg { numTests = 100, maxSize = 100, maxShrinks = m, maxDiscard = 9 }) p of
            C.Failure { counterexample, shrinks, ... } => counterexample ^ " in " ^ S.int shrinks
          | _ => "?"
      (* the first case is 21; its candidates are 0, 11, 16, ...: 0 passes *)
      val () = checkString "maxShrinks 0 reports the value as drawn" ("21 in 0", limited 0 lt5)
      val () = checkString "maxShrinks 1 stops after one step" ("11 in 1", limited 1 lt5)
      val () = checkString "a limit that is not reached changes nothing" ("5 in 3", limited 50 lt5)
      val stuck = C.forAllShrink (C.choose (~10, ~1)) (fn n => [n div 2]) S.int (fn n => n >= 0)
      val () = checkString "the limit applies to a user shrinker" ("~1 in 50", limited 50 stuck)
      val () = checkString "which stops by itself after 10000 steps" ("~1 in 10000",
                 limited 20000 stuck)
      (* pinned: unlimited, this takes 3 steps to [63, 37] *)
      val () = checkString "integrated shrinking, unlimited" ("[63, 37] in 3", limited 50 sumProp)
      val () = check "the limit applies to integrated shrinking"
                 (String.isSuffix " in 2" (limited 2 sumProp)
                  andalso limited 2 sumProp <> "[63, 37] in 2")
      (* a tree with one path of 15000 steps *)
      fun chain n = C.Rose (n, fn () => if n > 0 then [chain (n - 1)] else [])
      val deep = C.forAll (C.fromRose (fn _ => fn _ => chain 15000)) S.int (fn _ => false)
      val () = checkString "checkWith stops a long integrated path at maxShrinks"
                 ("5000 in 10000",
                  case run' deep of
                      C.Failure { counterexample, shrinks, ... } => counterexample ^ " in " ^ S.int shrinks
                    | _ => "?")
      val () = check "check follows it to the end, as it always did"
                 (C.quickCheck deep
                  = C.Failed { counterexample = "0", seed = s0, shrinks = 15000, tests = 1 })

      (* ---- replay ----------------------------------------------------- *)
      val () = section "caseSeed / size / recheck"
      fun replayOk p =
        case run' p of
            C.Failure { caseSeed, size, counterexample, shrinks, tests, seed, discarded, ... } =>
              seed = s0
              andalso discarded = 0
              (* case k of 100 runs at size k, seeded with output word k *)
              andalso size = tests
              andalso caseSeed = List.last (#1 (R.words tests (R.seed s0)))
              andalso (case C.recheck { caseSeed = caseSeed, size = size } p of
                           C.Failure f =>
                             #counterexample f = counterexample andalso #shrinks f = shrinks
                             andalso #tests f = 1 andalso #caseSeed f = caseSeed
                             andalso #seed f = caseSeed andalso #size f = size
                         | _ => false)
          | _ => false
      val lenProp = C.forAll (C.listOf c) showInts (fn xs => length xs < 7)
      val () = check "a failure on the first case replays" (replayOk lt5)
      val () = check "a failure on a later case replays" (replayOk lenProp)
      val () = check "and so do others" (List.all replayOk [listProp, sumProp, stuck])
      val () = check "the later failure is not on the first case"
                 (case run' lenProp of C.Failure { tests, ... } => tests > 5 | _ => false)
      val () = check "recheck of a case that passes"
                 (case C.recheck { caseSeed = 0w1, size = 10 } truth of
                      C.Success { tests = 1, discarded = 0, seed = 0w1, ... } => true | _ => false)
      val () = check "recheck of a case that is discarded"
                 (case C.recheck { caseSeed = 0w1, size = 10 } (C.forAllP c S.int (fn _ => C.discard)) of
                      C.GaveUp { tests = 0, discarded = 1, ... } => true | _ => false)
      val () = check "recheck reports a generator failure"
                 (ce (C.recheck { caseSeed = 0w1, size = 10 }
                        (C.forAll (C.filter (fn _ => false) c) S.int (fn _ => true)))
                  = "<generator failed: filter: no value satisfied the predicate in 1000 tries>")
      val () = check "recheck keeps the labels of the case"
                 (case C.recheck { caseSeed = 0w1, size = 10 }
                         (C.forAllP c S.int (fn _ => C.label "x" C.tt)) of
                      C.Success { labels = [("x", 1)], ... } => true | _ => false)

      (* ---- exceptions ------------------------------------------------- *)
      val () = section "the exception a body raised"
      fun exnOf p = case run' p of C.Failure { exn, ... } => exn | _ => SOME "?"
      fun raising f = C.forAll c S.int (fn n => if n > 20 then f n else true)
      val () = check "none when the body returns false" (exnOf lt5 = NONE)
      val () = check "Fail carries its message, for the minimal counterexample"
                 (exnOf (raising (fn n => raise Fail ("n = " ^ S.int n))) = SOME "Fail: n = 21")
      val () = check "TestFailure carries its message"
                 (exnOf (raising (fn _ => raise Test.TestFailure "expected 1")) 
                  = SOME "TestFailure: expected 1")
      val () = check "another exception is named"
                 (exnOf (raising (fn _ => raise Boom)) = SOME "Boom"
                  andalso exnOf (raising (fn n => n div 0 = 0)) = SOME "Div"
                  andalso exnOf (raising (fn _ => hd [])) = SOME "Empty"
                  andalso exnOf (raising (fn _ => raise Subscript)) = SOME "Subscript")
      val () = check "the counterexample is still shrunk"
                 (ce (run' (C.forAll c S.int (fn n => if n > 7 then raise Boom else true))) = "8")
      val () = checkString "check reports it as before, without the exception"
                 ("*** Failed! Falsifiable (after 1 tests):\n\
                  \  counterexample: 21\n  seed: 853C49E6748FEA9B\n",
                  C.report (C.quickCheck (raising (fn _ => raise Boom))))
      val noted =
        C.forAllP c S.int
          (fn n => C.counterexample ("double: " ^ S.int (2 * n))
                     (C.counterexample "second note"
                        (if n > 20 then raise Fail "too big" else C.tt)))
      val () = check "an exception leaves no notes: the body never returned"
                 (case run' noted of C.Failure { notes = [], exn = SOME "Fail: too big", ... } => true
                                   | _ => false)
      val noted2 =
        C.forAllP c S.int
          (fn n => C.counterexample ("double: " ^ S.int (2 * n))
                     (C.counterexample "second note" (C.bool' (n <= 20))))
      val () = checkString "reportOutcome of a failure"
                 ("*** Failed! Falsifiable (after 1 tests):\n\
                  \  counterexample: 21\n\
                  \  double: 42\n\
                  \  second note\n\
                  \  seed: 853C49E6748FEA9B\n\
                  \  replay: recheck {caseSeed = 0wx"
                  ^ Word64.toString (hd (#1 (R.words 1 (R.seed s0)))) ^ ", size = 1}\n",
                  C.reportOutcome (run' noted2))
      val () = checkString "reportOutcome names the exception"
                 ("*** Failed! Falsifiable (after 1 tests):\n\
                  \  counterexample: 21\n\
                  \  exception: Fail: too big\n\
                  \  seed: 853C49E6748FEA9B\n\
                  \  replay: recheck {caseSeed = 0wx"
                  ^ Word64.toString (hd (#1 (R.words 1 (R.seed s0)))) ^ ", size = 1}\n",
                  C.reportOutcome (run' noted))
      val () = checkString "check appends the notes to the counterexample"
                 ("*** Failed! Falsifiable (after 1 tests):\n\
                  \  counterexample: 21\n  double: 42\n  second note\n\
                  \  seed: 853C49E6748FEA9B\n",
                  C.report (C.quickCheck noted2))

      (* ---- discards --------------------------------------------------- *)
      val () = section "discard / implies / GaveUp"
      val evenOnly =
        C.forAllP c S.int
          (fn n => C.implies (n mod 2 = 0) (C.label (if n mod 2 = 0 then "even" else "odd") C.tt))
      val () = check "discarded cases are replaced, not counted"
                 (case run' evenOnly of
                      C.Success { tests = 100, discarded, labels = [("even", 100)], ... } =>
                        discarded > 50 andalso discarded < 200
                    | _ => false)
      val () = check "the same through check"
                 (C.quickCheck evenOnly = C.Passed { tests = 100, labels = [("even", 100)] })
      val () = check "reportOutcome counts the discards"
                 (case run' evenOnly of
                      out as C.Success { discarded, ... } =>
                        C.reportOutcome out
                        = "+++ OK, passed 100 tests; " ^ S.int discarded
                          ^ " discarded.\n  100% even\n"
                    | _ => false)
      val never' = C.forAllP c S.int (fn _ => C.discard)
      val () = check "all discards: gives up after maxDiscard + 1"
                 (case run' never' of
                      C.GaveUp { tests = 0, discarded = 1001, ... } => true | _ => false)
      fun gaveUpAt m p =
        case C.checkWith (cfg { numTests = 100, maxSize = 100, maxShrinks = 9, maxDiscard = m }) p of
            C.GaveUp { tests, discarded, ... } => (tests, discarded)
          | C.Success { tests, discarded, ... } => (tests, ~ discarded)
          | _ => (~1, ~1)
      val () = check "maxDiscard 0 gives up at the first discard" (gaveUpAt 0 never' = (0, 1))
      val () = check "maxDiscard 5 tolerates five" (gaveUpAt 5 never' = (0, 6))
      val someDiscard = C.forAllP C.getSize S.int (fn n => C.implies (n <> 3) C.tt)
      (* exactly one case, at size 3, is discarded and retried at size 3: endlessly *)
      val () = check "the tests passed before giving up are counted"
                 (gaveUpAt 4 someDiscard = (2, 5))
      val () = checkString "reportOutcome of GaveUp"
                 ("*** Gave up! Passed only 2 tests; 5 discarded.\n",
                  C.reportOutcome (C.checkWith
                    (cfg { numTests = 100, maxSize = 100, maxShrinks = 9, maxDiscard = 4 })
                    someDiscard))
      val () = checkString "check gives up after ten discards per test"
                 ("*** Failed! Falsifiable (after 0 tests):\n\
                  \  counterexample: <gave up: 0 tests passed, 1001 discarded>\n\
                  \  seed: 853C49E6748FEA9B\n",
                  C.report (C.quickCheck never'))
      val () = checkString "toResult of GaveUp keeps the run's seed"
                 ("<gave up: 8 tests passed, 3 discarded> 2A",   (* sizes 1 x 8, then 2 *)
                  case C.toResult (C.checkWith { seed = 0wx2A, numTests = 9, maxSize = 2
                                               , maxShrinks = 9, maxDiscard = 2 }
                                     (C.forAllP C.getSize S.int (fn n => C.implies (n <> 2) C.tt))) of
                      C.Failed { counterexample, seed, ... } =>
                        counterexample ^ " " ^ Word64.toString seed
                    | _ => "?")
      val () = checkString "a discarded candidate is not a counterexample" ("30",
                 ce (run' (C.forAllP c S.int (fn n => C.implies (n >= 10) (C.bool' (n < 30))))))
      val () = check "the value reported is never a discarded one"
                 (case Int.fromString
                         (ce (run' (C.forAllP c S.int
                                      (fn n => C.implies (n mod 2 = 1) (C.bool' (n < 30)))))) of
                      SOME n => n mod 2 = 1 andalso n >= 30
                    | NONE => false)
      val ran = ref 0
      val lazyProp =
        C.forAllP (C.choose (0, 5)) S.int
          (fn n => C.impliesLazy (n <> 0) (fn () => (ran := !ran + 1; C.bool' (100 div n >= 0))))
      val () = check "impliesLazy does not run the body of a rejected case"
                 (case run' lazyProp of
                      C.Success { tests = 100, discarded, ... } => discarded > 0 andalso !ran = 100
                    | _ => false)
      val () = check "implies evaluates its argument first, so a raise is a failure"
                 (case run' (C.forAllP (C.choose (0, 5)) S.int
                               (fn n => C.implies (n <> 0) (C.bool' (100 div n >= 0)))) of
                      C.Failure { counterexample = "0", exn = SOME "Div", ... } => true
                    | _ => false)
      val () = check "implies true is the property" (C.toResult (run' (C.forAllP c S.int
                 (fn n => C.implies true (C.bool' (n < 5))))) = C.quickCheck lt5)

      (* ---- property combinators --------------------------------------- *)
      val () = section "conjoin / disjoin"
      val lt7 = C.forAll c S.int (fn n => n < 7)
      fun lab l = C.forAllP c S.int (fn _ => C.label l C.tt)
      val () = check "conjoin of passing parts passes, with the labels of each"
                 (C.quickCheck (C.conjoin [lab "a", truth, lab "b"])
                  = C.Passed { tests = 100, labels = [("a", 100), ("b", 100)] })
      val () = checkString "conjoin reports the first failing part" ("7",
                 ce (run' (C.conjoin [truth, lt7, lt5])))
      val () = check "conjoin [] passes" (C.isSuccess (run' (C.conjoin [])))
      val () = check "conjoin parts draw from different streams"
                 (case run' (C.conjoin [C.forAllP c S.int (fn n => C.label ("a" ^ S.int n) C.tt),
                                        C.forAllP c S.int (fn n => C.label ("b" ^ S.int n) C.tt)]) of
                      C.Success { labels, ... } =>
                        let fun side p =
                              List.mapPartial (fn (l, k) =>
                                if String.isPrefix p l then SOME (String.extract (l, 1, NONE), k)
                                else NONE) labels
                        in length (side "a") > 30 andalso side "a" <> side "b" end
                    | _ => false)
      val () = check "disjoin passes when one part does"
                 (C.isSuccess (run' (C.disjoin [lt5, truth]))
                  andalso C.isSuccess (run' (C.disjoin [truth, lt5])))
      val () = check "disjoin takes the labels of the part that passed"
                 (C.quickCheck (C.disjoin [C.forAll c S.int (fn _ => false), lab "b", lab "c"])
                  = C.Passed { tests = 100, labels = [("b", 100)] })
      val () = checkString "disjoin reports every counterexample" ("5; 7",
                 ce (run' (C.disjoin [lt5, lt7])))
      fun countdown n = C.forAllShrink (C.pure n) dec S.int (fn _ => false)
      val () = check "disjoin adds up the shrink steps"
                 (case run' (C.disjoin [countdown 3, countdown 5]) of
                      C.Failure { counterexample = "0; 0", shrinks = 8, ... } => true
                    | _ => false)
      val () = checkString "disjoin [] fails" ("<no alternatives>", ce (run' (C.disjoin [])))
      val () = check "a discarding part of a conjoin discards the case"
                 (case run' (C.conjoin [never', truth]) of C.GaveUp _ => true | _ => false)
      val () = check "unless another part fails"
                 (ce (run' (C.conjoin [never', lt5])) = "5")
      val () = check "a discarding part of a disjoin is passed over"
                 (C.isSuccess (run' (C.disjoin [never', truth])))
      val () = check "but a disjoin with no passing part and a discard is a discard"
                 (case run' (C.disjoin [never', C.forAll c S.int (fn _ => false)]) of
                      C.GaveUp _ => true | _ => false)

      val () = section "expectFailure / withTests / withMaxSize / once"
      val () = check "expectFailure of a false property succeeds at the failing case"
                 (case run' (C.expectFailure lt5) of
                      out as C.FailedAsExpected { counterexample = "5", tests = 1, ... } =>
                        C.isSuccess out
                        andalso C.reportOutcome out = "+++ OK, failed as expected (after 1 test).\n"
                    | _ => false)
      val () = check "through check it is a pass after that many tests"
                 (C.quickCheck (C.expectFailure lenProp)
                  = C.Passed { tests = (case run' lenProp of C.Failure { tests, ... } => tests
                                                            | _ => ~1), labels = [] })
      val () = check "expectFailure of a true property fails"
                 (case run' (C.expectFailure truth) of
                      out as C.NoExpectedFailure { tests = 100, ... } =>
                        not (C.isSuccess out)
                        andalso C.reportOutcome out
                                = "*** Failed! Passed 100 tests (expected a failure).\n"
                    | _ => false)
      val () = checkString "through check it is a failure"
                 ("<expected a failure, but 100 tests passed>",
                  ceOf (C.quickCheck (C.expectFailure truth)))
      val sizeLabel = C.forAllP C.getSize S.int (fn n => C.label (S.int n) C.tt)
      fun labelsOf p = case run' p of C.Success { labels, ... } => List.map #1 labels | _ => ["?"]
      val () = check "withTests overrides the count of checkWith and of check"
                 ((case run' (C.withTests 7 truth) of C.Success { tests = 7, ... } => true | _ => false)
                  andalso C.check { seed = s0, numTests = 100 } (C.withTests 7 truth)
                          = C.Passed { tests = 7, labels = [] })
      val () = check "withTests 0 runs nothing"
                 (case run' (C.withTests 0 lt5) of C.Success { tests = 0, ... } => true | _ => false)
      val () = checkStringList "once runs one case, at full size" (["100"], labelsOf (C.once sizeLabel))
      val () = checkStringList "withMaxSize sets the last size" (["1", "5", "9"],
                 labelsOf (C.withTests 3 (C.withMaxSize 9 sizeLabel)))
      val () = checkStringList "in either order" (["1", "5", "9"],
                 labelsOf (C.withMaxSize 9 (C.withTests 3 sizeLabel)))
      val () = check "the settings survive expectFailure"
                 (case run' (C.expectFailure (C.withTests 3 truth)) of
                      C.NoExpectedFailure { tests = 3, ... } => true | _ => false)

      val () = section "counterexample / eq / forAll2 / forAll3 / forAllShrinkP"
      fun notesOf p = case run' p of C.Failure { notes, ... } => notes | _ => ["?"]
      val () = checkStringList "notes are listed outermost first" (["a", "b"],
                 notesOf (C.forAllP c S.int (fn _ => C.counterexample "a" (C.counterexample "b" C.ff))))
      val () = check "notes of a passing case are dropped" (C.isSuccess (run' (C.forAllP c S.int
                 (fn _ => C.counterexample "a" C.tt))))
      val () = checkStringList "the notes are those of the shrunk value" (["n = 5"],
                 notesOf (C.forAllP c S.int
                            (fn n => C.counterexample ("n = " ^ S.int n) (C.bool' (n < 5)))))
      val () = check "eq passes on equal values"
                 (C.isSuccess (run' (C.forAllP c S.int (fn n => C.eq S.int (n + n, 2 * n)))))
      val () = checkStringList "eq reports both sides" (["left:  5", "right: 4"],
                 notesOf (C.forAllP c S.int (fn n => C.eq S.int (n, Int.min (n, 4)))))
      val () = checkString "forAll2 shows a pair and shrinks both" ("(5, false)",
                 ce (run' (C.forAll2 (c, S.int) (C.bool, S.bool) (fn (n, b) => n < 5 orelse b))))
      val () = check "forAll2 draws what tuple2 draws"
                 (C.toResult (run' (C.forAll2 (c, S.int) (c, S.int) (fn (a, b) => a + b < 150)))
                  = C.quickCheck (C.forAll (C.tuple2 (c, c)) (S.pair (S.int, S.int))
                                    (fn (a, b) => a + b < 150)))
      val () = check "forAll2P keeps labels"
                 (C.quickCheck (C.forAll2P (c, S.int) (C.bool, S.bool) (fn _ => C.label "x" C.tt))
                  = C.Passed { tests = 100, labels = [("x", 100)] })
      val () = checkString "forAll3 shows a triple" ("(0, false, #\"a\")",
                 ce (run' (C.forAll3 (c, S.int) (C.bool, S.bool) (C.char, S.char) (fn _ => false))))
      val () = check "forAll3P keeps labels"
                 (C.quickCheck (C.forAll3P (c, S.int) (c, S.int) (c, S.int) (fn _ => C.label "y" C.tt))
                  = C.Passed { tests = 100, labels = [("y", 100)] })
      val () = check "forAllShrinkP keeps labels"
                 (C.quickCheck (C.forAllShrinkP c dec S.int (fn _ => C.label "z" C.tt))
                  = C.Passed { tests = 100, labels = [("z", 100)] })
      val () = check "forAllShrinkP shrinks with the shrinker, as forAllShrink does"
                 (C.quickCheck (C.forAllShrinkP c dec S.int (fn n => C.bool' (n < 5)))
                  = C.quickCheck (C.forAllShrink c dec S.int (fn n => n < 5)))

      (* ---- coverage ---------------------------------------------------- *)
      val () = section "cover / tabulate"
      fun four p = C.checkWith (cfg { numTests = 4, maxSize = 100, maxShrinks = 9, maxDiscard = 9 }) p
      (* sizes 1, 34, 67, 100 *)
      fun coverSize pct = C.forAllP C.getSize S.int (fn n => C.cover pct (n = 1) "one" C.tt)
      val () = checkString "a requirement that is met exactly"
                 ("+++ OK, passed 4 tests.\n  25.0% one (required 25.0%)\n",
                  C.reportOutcome (four (coverSize 25.0)))
      val () = checkString "a requirement that is missed by a tenth"
                 ("*** Insufficient coverage (after 4 tests):\n  only 25.0% one, required 25.1%\n",
                  C.reportOutcome (four (coverSize 25.1)))
      val () = check "it is not a success" (not (C.isSuccess (four (coverSize 25.1))))
      val () = check "the stats carry the requirement in tenths and the count"
                 (case four (coverSize 25.1) of
                      C.InsufficientCoverage { coverage = [{ label = "one", required = 251, count = 1 }]
                                             , tests = 4, ... } => true
                    | _ => false)
      val () = checkString "check reports missed coverage as a failure"
                 ("<insufficient coverage: 25.0% one, required 25.1%>",
                  ceOf (C.check { seed = s0, numTests = 4 } (coverSize 25.1)))
      val () = check "over 100 percent asks for every case, under 0 and NaN for none"
                 (case four (C.forAllP C.getSize S.int
                               (fn _ => C.cover 150.0 true "all"
                                          (C.cover ~5.0 false "none" (C.cover (0.0 / 0.0) false "nan" C.tt)))) of
                      C.Success { coverage = [ { label = "all", required = 1000, count = 4 }
                                             , { label = "nan", required = 0, count = 0 }
                                             , { label = "none", required = 0, count = 0 } ], ... } => true
                    | _ => false)
      val () = check "a label used twice in a case counts once, with the higher requirement"
                 (case four (C.forAllP C.getSize S.int
                               (fn n => C.cover 10.0 (n = 1) "x" (C.cover 20.0 true "x" C.tt))) of
                      C.Success { coverage = [{ label = "x", required = 200, count = 4 }], ... } => true
                    | _ => false)
      val () = check "cover does not add a label" (case four (coverSize 25.0) of
                 C.Success { labels = [], ... } => true | _ => false)
      val () = check "a failing case wins over coverage"
                 (ce (four (C.forAllP C.getSize S.int (fn n => C.cover 99.0 false "x" (C.bool' (n < 50)))))
                  = "67")
      val () = checkString "tabulate prints each value's share of its table"
                 ("+++ OK, passed 4 tests.\n\
                  \  parity (4 values):\n    50.0% even\n    50.0% odd\n\
                  \  size (8 values):\n    50.0% any\n    25.0% big\n    25.0% small\n",
                  C.reportOutcome (four (C.forAllP C.getSize S.int
                    (fn n => C.tabulate "size" ["any", if n > 50 then "big" else "small"]
                               (C.tabulate "parity" [if n mod 2 = 0 then "even" else "odd"] C.tt)))))
      val () = checkString "percentages are rounded half up to one decimal"
                 ("+++ OK, passed 1 tests.\n  t (16 values):\n    93.8% y\n    6.3% x\n",
                  C.reportOutcome (run' (C.once (C.forAllP c S.int
                    (fn _ => C.tabulate "t" ("x" :: List.tabulate (15, fn _ => "y")) C.tt)))))
      val () = checkString "thirds"
                 ("+++ OK, passed 1 tests.\n  t (3 values):\n    66.7% a\n    33.3% b\n",
                  C.reportOutcome (run' (C.once (C.forAllP c S.int
                    (fn _ => C.tabulate "t" ["a", "b", "a"] C.tt)))))
      val () = check "an empty tabulate adds nothing" (case four (C.forAllP c S.int
                 (fn _ => C.tabulate "t" [] C.tt)) of C.Success { tables = [], ... } => true | _ => false)
      val () = check "tables and coverage do not reach check's result"
                 (C.check { seed = s0, numTests = 4 }
                    (C.forAllP c S.int (fn _ => C.tabulate "t" ["a"] (C.cover 1.0 true "c" C.tt)))
                  = C.Passed { tests = 4, labels = [] })
      val () = checkString "labels, then coverage, then tables"
                 ("+++ OK, passed 4 tests.\n  100% l\n  100.0% c (required 1.0%)\n\
                  \  t (4 values):\n    100.0% a\n",
                  C.reportOutcome (four (C.forAllP c S.int
                    (fn _ => C.tabulate "t" ["a"] (C.cover 1.0 true "c" (C.label "l" C.tt))))))

      (* ---- goldens ---------------------------------------------------- *)
      val () = section "minimal counterexamples at the default seed"
      fun rep p = C.report (C.quickCheck p)
      fun failure (tests, shrinks, value) =
        "*** Failed! Falsifiable (after " ^ S.int tests ^ " tests"
        ^ (if shrinks > 0 then " and " ^ S.int shrinks ^ " shrinks" else "")
        ^ "):\n  counterexample: " ^ value ^ "\n  seed: 853C49E6748FEA9B\n"
      (* pinned test and shrink counts; the values follow from the properties,
         except [63, 37]: greedy shrinking stops at a list whose elements
         cannot shrink one at a time without the sum passing *)
      val () = checkString "sorted" (failure (3, 9, "[1, 0]"),
                 rep (C.forAll (C.listOf c) showInts sorted))
      val () = checkString "sum below 100" (failure (3, 3, "[63, 37]"), rep sumProp)
      val () = checkString "shorter than 7" (failure (10, 7, "[0, 0, 0, 0, 0, 0, 0]"), rep lenProp)
      val () = checkString "no q in a string" (failure (16, 13, "\"q\""),
                 rep (C.forAll C.string S.string (not o String.isSubstring "q")))
      val () = checkString "every element at most 5" (failure (2, 7, "[6]"), rep listProp)
      val wideInt = C.choose (~1000000000, 1000000000)
      val () = check "choose over two billion values stays in range"
                 (List.all (fn n => n >= ~1000000000 andalso n <= 1000000000)
                    (C.sampleN 500 s0 wideInt)
                  andalso List.exists (fn n => n < ~500000000) (C.sampleN 500 s0 wideInt)
                  andalso List.exists (fn n => n > 500000000) (C.sampleN 500 s0 wideInt))
      val () = checkString "and shrinks to the failing boundary" ("123456789",
                 minimal wideInt S.int (fn n => n < 123456789))
      val () = checkString "from below as well" ("~123456789",
                 minimal wideInt S.int (fn n => n > ~123456789))

      val () = section "generate and check, pinned for three seeds"
      val three = [0w1, 0w2, 0wxDEADBEEF]
      val () = checkStringList "sampleN 8 (choose (0, 100))"
                 ([ "[43, 67, 44, 100, 84, 71, 63, 96]"
                  , "[8, 25, 31, 7, 20, 92, 19, 32]"
                  , "[59, 33, 81, 84, 81, 43, 15, 79]" ],
                  List.map (fn w => showInts (C.sampleN 8 w c)) three)
      val () = checkStringList "generate (listOf (choose (0, 100))) at size 6"
                 (["[67, 44]", "[25, 31, 7, 20]", "[33, 81]"],
                  List.map (fn w => showInts (valueOf (C.listOf c) 6 w)) three)
      val () = checkStringList "generate string at size 6"
                 (["\"q3\"", "\"Fr8 \"", "\"zF\""],
                  List.map (fn w => S.string (valueOf C.string 6 w)) three)
      val () = checkStringList "check: every element at most 5"
                 ([ "*** Failed! Falsifiable (after 2 tests and 6 shrinks):\n\
                    \  counterexample: [6]\n  seed: 1\n"
                  , "*** Failed! Falsifiable (after 4 tests and 7 shrinks):\n\
                    \  counterexample: [6]\n  seed: 2\n"
                  , "*** Failed! Falsifiable (after 2 tests and 8 shrinks):\n\
                    \  counterexample: [6]\n  seed: DEADBEEF\n" ],
                  List.map (fn w => C.report (C.check { seed = w, numTests = 100 } listProp)) three)
      val () = checkStringList "check: sum below 100"
                 ([ "*** Failed! Falsifiable (after 3 tests and 5 shrinks):\n\
                    \  counterexample: [26, 74]\n  seed: 1\n"
                  , "*** Failed! Falsifiable (after 4 tests and 7 shrinks):\n\
                    \  counterexample: [10, 90]\n  seed: 2\n"
                  , "*** Failed! Falsifiable (after 5 tests and 4 shrinks):\n\
                    \  counterexample: [63, 11, 26]\n  seed: DEADBEEF\n" ],
                  List.map (fn w => C.report (C.check { seed = w, numTests = 50 } sumProp)) three)
      val () = checkStringList "check: label counts"
                 ([ "+++ OK, passed 40 tests.\n  60% odd\n  40% even\n"
                  , "+++ OK, passed 40 tests.\n  55% even\n  45% odd\n"
                  , "+++ OK, passed 40 tests.\n  55% odd\n  45% even\n" ],
                  List.map (fn w => C.report (C.check { seed = w, numTests = 40 } parity)) three)

      (* ---- laws -------------------------------------------------------- *)
      val () = section "shrink trees of the built-in generators"
      (* no candidate equals its parent, and the paths through the first and
         through the last candidate both end *)
      fun wellFounded name eq g size =
        check (name ^ ": no candidate equals its parent; trees are finite")
          (allSeeds (fn w =>
             let val t = treeOf g size w
             in edges (fn (p, k) => not (eq (p, k))) 3 4 t
                andalso pathLen hd t >= 0 andalso pathLen List.last t >= 0 end))
      (* for ranges too wide to walk one unit at a time: the first path only *)
      fun wellFoundedFirst name eq g size =
        check (name ^ ": no candidate equals its parent; the first path ends")
          (allSeeds (fn w =>
             let val t = treeOf g size w
             in edges (fn (p, k) => not (eq (p, k))) 3 4 t andalso pathLen hd t >= 0 end))
      val () = wellFounded "bool" (op =) C.bool 10
      val () = wellFounded "int" (op =) C.int 100
      val () = wellFounded "choose" (op =) (C.choose (~50, 1000)) 10
      val () = wellFounded "choose below 0" (op =) (C.choose (~100, ~3)) 10
      val () = wellFounded "real" Real.== C.real 10
      val () = wellFounded "realRange" Real.== (C.realRange (~2.0, 5.0)) 10
      val () = wellFounded "char" (op =) C.char 10
      val () = wellFounded "charRange" (op =) (C.charRange (#"c", #"x")) 10
      val () = wellFounded "string" (op =) C.string 6
      val () = wellFounded "elements" (op =) (C.elements [10, 20, 30, 40, 50]) 10
      val () = wellFounded "oneof" (op =) alts 10
      val () = wellFounded "frequency" (op =) (C.frequency wl) 10
      val () = wellFounded "option" (op =) (C.option c) 10
      val () = wellFounded "listOf" (op =) (C.listOf (C.choose (0, 20))) 8
      val () = wellFounded "listOfLen" (op =) (C.listOfLen 4 (C.choose (0, 20))) 8
      val () = wellFounded "nonEmptyListOf" (op =) (C.nonEmptyListOf (C.choose (0, 20))) 6
      val () = wellFounded "tuple2" (op =) (C.tuple2 (c, C.bool)) 10
      val () = wellFounded "tuple3" (op =) (C.tuple3 (C.choose (0, 20), C.bool, C.choose (0, 20))) 10
      val () = wellFounded "map" (op =) (C.map (fn n => n * 2) c) 10
      val () = wellFounded "bind" (op =) (C.bind (C.choose (0, 4)) (fn n => C.listOfLen n (C.choose (0, 9)))) 10
      val () = wellFounded "filter" (op =) (C.filter (fn n => n mod 3 = 0) c) 10
      val () = wellFounded "word8" (op =) C.word8 10
      val () = wellFoundedFirst "word32" (op =) C.word32 10
      val () = wellFoundedFirst "word64" (op =) C.word64 10
      val () = wellFoundedFirst "realFrom" Real.== (C.realFrom unit100) 10
      val () = wellFounded "word64Range" (op =) (C.word64Range (0w10, 0w500)) 10
      val () = wellFounded "intInfRange" (op =) (C.intInfRange (~500, 500)) 10
      val () = wellFounded "chooseFrom" (op =) (C.chooseFrom { lo = 0, hi = 300, origin = 150 }) 10
      val () = wellFounded "alphaNum" (op =) C.alphaNum 10
      val () = wellFoundedFirst "codePoint" (op =) C.codePoint 10
      val () = wellFoundedFirst "utf8String" (op =) C.utf8String 4
      val () = wellFounded "choice" (op =) (C.choice lowHigh) 10
      val () = wellFounded "weighted" (op =) (C.weighted wl) 10
      val () = wellFounded "listOfRange" (op =) (C.listOfRange (2, 8) (C.choose (0, 20))) 8
      val () = wellFounded "sublist" (op =) (C.sublist twenty) 8
      val () = wellFounded "permutation" (op =) (C.permutation 6) 8
      val () = wellFounded "uniqueListOf" (op =) (C.uniqueListOf (op =) (C.choose (0, 20))) 8
      val () = wellFounded "recursive" (op =) eg' 30
      val () = check "choose candidates stay in range"
                 (allSeeds (fn w => edges (fn (_, k) => k >= ~50 andalso k <= 1000) 4 4
                                      (treeOf (C.choose (~50, 1000)) 5 w)
                                    andalso edges (fn (_, k) => k >= ~100 andalso k <= ~3) 4 4
                                      (treeOf (C.choose (~100, ~3)) 5 w)))
      val () = check "charRange candidates stay in range"
                 (allSeeds (fn w => edges (fn (_, k) => k >= #"c" andalso k <= #"x") 4 4
                                      (treeOf (C.charRange (#"c", #"x")) 5 w)))
      val () = check "char candidates are printable"
                 (allSeeds (fn w => edges (fn (_, k) => Char.ord k >= 32 andalso Char.ord k <= 126) 4 4
                                      (treeOf C.char 5 w)))
      val () = check "filter candidates satisfy the predicate"
                 (allSeeds (fn w =>
                    edges (fn (_, k) => k mod 3 = 0) 4 6 (treeOf (C.filter (fn n => n mod 3 = 0) c) 5 w)
                    andalso edges (fn (_, k) => length k >= 2) 3 6
                              (treeOf (C.suchThat (C.listOf c) (fn xs => length xs >= 2)) 6 w)))
      val () = check "listOf candidates: one element fewer, or one element smaller"
                 (allSeeds (fn w =>
                    edges (fn (p, k) =>
                             (length k = length p - 1 andalso isSubsequence (k, p))
                             orelse (length k = length p andalso sum k < sum p)) 2 8
                      (treeOf (C.listOf c) 8 w)))

      val () = section "map and bind laws, on roots and first-level candidates"
      fun sameTop (a, b) = C.root a = C.root b andalso childRoots a = childRoots b
      val lg = C.listOf c
      fun f xs = List.map (fn x => x + 1) xs
      fun g' xs = List.rev xs
      val () = check "map identity"
                 (allSeeds (fn w => sameTop (treeOf (C.map (fn x => x) lg) 8 w, treeOf lg 8 w)))
      val () = check "map composition"
                 (allSeeds (fn w => sameTop (treeOf (C.map f (C.map g' lg)) 8 w,
                                             treeOf (C.map (f o g') lg) 8 w)))
      (* bind runs its continuation on the stream's second state, which is
         where tuple2 runs its second component *)
      fun k n = C.listOfLen 3 (C.choose (0, n + 5))
      val () = check "bind left identity: bind (pure a) k is k a"
                 (allSeeds (fn w =>
                    sameTop (treeOf (C.bind (C.pure 7) k) 8 w,
                             C.roseMap #2 (treeOf (C.tuple2 (C.pure (), k 7)) 8 w))))
      val () = check "bind right identity: bind g pure is g"
                 (allSeeds (fn w =>
                    sameTop (treeOf (C.bind lg C.pure) 8 w,
                             C.roseMap #1 (treeOf (C.tuple2 (lg, C.pure ())) 8 w))))
      val () = check "bind shrinks the first value before the second"
                 (allSeeds (fn w =>
                    let val t = treeOf (C.bind (C.choose (1, 5)) (fn n => C.listOfLen n c)) 8 w
                    in case C.children t of
                           [] => true
                         | first :: _ =>
                             length (C.root t) = 1 orelse length (C.root first) < length (C.root t)
                    end))

      (* ---- found in review -------------------------------------------- *)
      val () = section "review: cover rounding"
      fun required pct =
        case four (C.forAllP c S.int (fn _ => C.cover pct true "x" C.tt)) of
            C.Success { coverage = [{ required, ... }], ... } => required
          | _ => ~1
      (* Real.round would give 122 and 0 under MLton, 123 and 1 under Poly/ML *)
      val () = checkIntList "half a tenth rounds up, whatever the compiler"
                 ([123, 1, 3, 5, 122, 0, 1000],
                  List.map required [12.25, 0.05, 0.25, 0.45, 12.24, 0.04, 99.96])
      val () = checkString "so 0.05 percent of no cases is a requirement that is missed"
                 ("*** Insufficient coverage (after 4 tests):\n  only 0.0% tiny, required 0.1%\n",
                  C.reportOutcome (four (C.forAllP c S.int (fn _ => C.cover 0.05 false "tiny" C.tt))))

      val () = section "review: discards raise the size"
      val longEnough =
        C.forAllP (C.listOf c) showInts
          (fn xs => C.implies (length xs >= 3) (C.bool' (length (List.rev xs) = length xs)))
      val () = check "a precondition no size-1 value meets does not use up the run"
                 (case run' longEnough of
                      C.Success { tests = 100, discarded, ... } => discarded > 0 andalso discarded < 500
                    | _ => false)
      val () = check "nor through check"
                 (case C.quickCheck longEnough of C.Passed { tests = 100, ... } => true | _ => false)
      val () = check "nor at other seeds"
                 (List.all (fn w =>
                    C.isSuccess (C.checkWith { seed = w, numTests = 100, maxSize = 100
                                             , maxShrinks = 100, maxDiscard = 1000 } longEnough))
                    (take (seeds, 20)))
      (* case 1 runs at size 1 + discards div 10: sizes 1 and 2 are rejected
         for twenty discards, then every size is at least 3 *)
      val from3 = C.forAllP C.getSize S.int (fn n => C.implies (n >= 3) (C.label (S.int n) C.tt))
      val () = check "the size goes up by one every ten discards"
                 (case run' from3 of
                      C.Success { tests = 100, discarded = 20, labels, ... } =>
                        List.exists (fn (l, _) => l = "3") labels
                        andalso List.exists (fn (l, _) => l = "100") labels
                        andalso not (List.exists (fn (l, _) => l = "101") labels)
                    | _ => false)
      val () = check "and never above maxSize"
                 (case C.checkWith (cfg { numTests = 5, maxSize = 4, maxShrinks = 9, maxDiscard = 200 })
                         (C.forAllP C.getSize S.int (fn n => C.implies (n >= 5) C.tt)) of
                      C.GaveUp { tests = 0, discarded = 201, ... } => true | _ => false)
      val failsAt3 = C.forAllP C.getSize S.int (fn n => C.implies (n >= 3) C.ff)
      val () = check "a failure records the size it ran at, and replays"
                 (case run' failsAt3 of
                      C.Failure { size = 3, tests = 1, discarded = 20, caseSeed, counterexample = "3", ... } =>
                        ce (C.recheck { caseSeed = caseSeed, size = 3 } failsAt3) = "3"
                    | _ => false)
      val () = check "recheck of a negative size raises Domain"
                 (raisesDomain (fn () => C.recheck { caseSeed = 0w1, size = ~1 } truth))

      val () = section "review: sizes past 32 bits"
      (* (i - 1) * (maxSize - 1) is above 2^31 in each of these *)
      val sizeOk = C.forAll C.getSize S.int (fn n => n >= 1)
      val () = check "3000 cases up to size 1000000"
                 (case C.checkWith (cfg { numTests = 3000, maxSize = 1000000, maxShrinks = 9
                                        , maxDiscard = 9 }) sizeOk of
                      C.Success { tests = 3000, ... } => true | _ => false)
      val () = check "the last of them runs at maxSize"
                 (case C.checkWith (cfg { numTests = 3000, maxSize = 1000000, maxShrinks = 0
                                        , maxDiscard = 9 })
                         (C.forAll C.getSize S.int (fn n => n < 1000000)) of
                      C.Failure { tests = 3000, size = 1000000, ... } => true | _ => false)
      val () = check "check with withMaxSize"
                 (C.check { seed = s0, numTests = 50000 } (C.withMaxSize 50000 sizeOk)
                  = C.Passed { tests = 50000, labels = [] })

      val () = section "review: weighted with zero weights between alternatives"
      val gappy = C.weighted [ (0, C.pure 55), (2, C.pure 1), (0, C.pure 66)
                             , (5, C.choose (10, 19)), (1, C.pure 100), (0, C.pure 77) ]
      val () = check "every value shrinks to the first alternative of positive weight"
                 (allSeeds (fn w => List.last (firstPath (treeOf gappy 5 w)) = 1))
      val () = check "and never to one of weight 0"
                 (allSeeds (fn w => edges (fn (_, k) => k <> 55 andalso k <> 66 andalso k <> 77) 4 6
                                      (treeOf gappy 5 w)))
      val () = check "the values are still those of frequency"
                 (allSeeds (fn w =>
                    valueOf gappy 5 w
                    = valueOf (C.frequency [ (0, C.pure 55), (2, C.pure 1), (0, C.pure 66)
                                           , (5, C.choose (10, 19)), (1, C.pure 100)
                                           , (0, C.pure 77) ]) 5 w))

      val () = section "review: codePoint shrinks across length classes"
      fun minimalAt w g show pred =
        ce (C.checkWith { seed = w, numTests = 300, maxSize = 100, maxShrinks = 10000
                        , maxDiscard = 9 } (C.forAll g show pred))
      (* U+E000 is inside the three-byte class, just above the surrogates *)
      val () = check "a boundary inside a class is reached at every seed"
                 (List.all (fn w => minimalAt w C.codePoint S.int (fn n => n < 57344) = "57344")
                    (take (seeds, 30)))
      val () = check "and so are 300, 55295 and 70000"
                 (List.all (fn w =>
                    minimalAt w C.codePoint S.int (fn n => n < 300) = "300"
                    andalso minimalAt w C.codePoint S.int (fn n => n < 55295) = "55295"
                    andalso minimalAt w C.codePoint S.int (fn n => n < 70000) = "70000")
                    (take (seeds, 30)))
      val () = check "a value below #\"a\" shrinks up to it"
                 (allSeeds (fn w =>
                    let val t = treeOf C.codePoint 5 w
                    in C.root t = 97 orelse hd (childRoots t) = 97 end))
      val () = check "the values drawn are spread over the classes as before"
                 (let val n = length (List.filter (fn x => x < 128) cps)
                  in n > 400 andalso n < 600 end)
    in
      ()
    end
end
