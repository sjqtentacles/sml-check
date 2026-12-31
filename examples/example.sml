(* example.sml

   A small, fully deterministic worked example for sml-check, exercised by
   `make example`. It demonstrates the headline feature -- INTEGRATED
   rose-tree shrinking automatically reducing a failing case to a minimal
   counterexample -- alongside a passing property and coverage statistics,
   a recursive generator with a failure that can be replayed on its own, and
   a run with discarded cases, a coverage requirement and a table.

   Every property uses the library's fixed default seed, so the output below
   is byte-identical on MLton and Poly/ML. *)

structure C = Check

fun showIntList xs =
  "[" ^ String.concatWith "," (List.map Int.toString xs) ^ "]"

fun line () = print "------------------------------------------------------------\n"

fun demo (title, claim, result) =
  ( line ()
  ; print (title ^ "\n")
  ; print ("  claim: " ^ claim ^ "\n\n")
  ; print (C.report result)
  ; print "\n" )

fun demoOutcome (title, claim, outcome) =
  ( line ()
  ; print (title ^ "\n")
  ; print ("  claim: " ^ claim ^ "\n\n")
  ; print (C.reportOutcome outcome)
  ; print "\n" )

(* An expression tree, its generator, and a simplifier with a mistake in it. *)
datatype expr = Lit of int | Neg of expr | Add of expr * expr

fun showExpr (Lit n) = "Lit " ^ C.Show.int n
  | showExpr (Neg e) = "Neg (" ^ showExpr e ^ ")"
  | showExpr (Add (a, b)) = "Add (" ^ showExpr a ^ ", " ^ showExpr b ^ ")"

fun eval (Lit n) = n
  | eval (Neg e) = ~ (eval e)
  | eval (Add (a, b)) = eval a + eval b

(* `recursive` picks a leaf at size <= 1 and halves the size at every node, so
   the tree is finite; `delay` is how the generator refers to itself. *)
fun genExpr () =
  C.recursive
    [ C.map Lit (C.choose (0, 9)) ]
    [ C.map Neg (C.delay genExpr)
    , C.map2 (fn a => fn b => Add (a, b)) (C.delay genExpr) (C.delay genExpr) ]

fun simplify (Add (e, Lit 0)) = simplify e
  | simplify (Add (a, b)) = Add (simplify a, simplify b)
  | simplify (Neg (Neg e)) = Neg (simplify e)        (* wrong: should be e *)
  | simplify (Neg e) = Neg (simplify e)
  | simplify e = e

fun main () =
  let
    (* 1. A FALSE property. The generator draws lists of ints in [0,1000];
          integrated shrinking collapses the first failing list all the way
          down to the minimal counterexample [6] (the shortest list whose
          smallest offending element still violates the claim). *)
    val falseProp =
      C.forAll (C.listOf (C.choose (0, 1000)))
        showIntList
        (fn xs => List.all (fn x => x <= 5) xs)

    (* 2. A property that holds for every generated case. *)
    val trueProp =
      C.forAll (C.listOf C.int)
        showIntList
        (fn xs => List.rev (List.rev xs) = xs)

    (* 3. Coverage statistics: the claim always holds, but we tag each case so
          `report` prints how the generated inputs were distributed. *)
    val coverProp =
      C.forAllP (C.choose (0, 100)) Int.toString
        (fn n =>
           C.classify (n mod 2 = 0) "even"
             (C.classify (n mod 2 <> 0) "odd"
                (C.classify (n < 50) "lower half"
                   (C.classify (n >= 50) "upper half"
                      (C.bool' (0 <= n andalso n <= 100))))))

    (* 4. A recursive generator. `eq` reports both sides of the comparison,
          and the report ends with the `recheck` argument that runs the
          failing case again without the ones before it. *)
    val simplifyProp =
      C.forAllP (genExpr ()) showExpr
        (fn e => C.eq C.Show.int (eval (simplify e), eval e))
    val simplifyOutcome = C.checkWith C.defaultConfig simplifyProp
    val replayed =
      case simplifyOutcome of
          C.Failure { caseSeed, size, ... } =>
            C.recheck { caseSeed = caseSeed, size = size } simplifyProp
        | other => other

    (* 5. Division, where a zero divisor is not a case at all: `impliesLazy`
          discards it without running the body. `cover` requires a share of
          the cases to have a large divisor, and `tabulate` counts a value
          per case in a named table. *)
    val divProp =
      C.forAll2P (C.choose (~50, 50), C.Show.int) (C.choose (~9, 9), C.Show.int)
        (fn (n, d) =>
           C.impliesLazy (d <> 0) (fn () =>
             C.cover 30.0 (abs d > 5) "divisor above 5"
               (C.tabulate "sign of n mod d"
                  [if n mod d = 0 then "zero" else if n mod d > 0 then "positive" else "negative"]
                  (C.eq C.Show.int ((n div d) * d + n mod d, n)))))
  in
    print "sml-check :: worked example\n";
    print "===========================\n\n";
    demo ( "1. A FALSE property -- shrunk to a minimal counterexample"
         , "every element of an int list is <= 5"
         , C.quickCheck falseProp );
    demo ( "2. A property that holds"
         , "rev (rev xs) = xs"
         , C.quickCheck trueProp );
    demo ( "3. Coverage statistics (classify)"
         , "0 <= n <= 100 over choose (0, 100)"
         , C.quickCheck coverProp );
    demoOutcome ( "4. A recursive generator, and a failure to replay"
                , "eval (simplify e) = eval e"
                , simplifyOutcome );
    print "  the same case, run alone with recheck:\n\n";
    print (C.reportOutcome replayed);
    print "\n";
    demoOutcome ( "5. Discards, a coverage requirement and a table"
                , "(n div d) * d + n mod d = n, for d <> 0"
                , C.checkWith C.defaultConfig divProp );
    line ()
  end
