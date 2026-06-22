(* example.sml

   A small, fully deterministic worked example for sml-check, exercised by
   `make example`. It demonstrates the headline feature -- INTEGRATED
   rose-tree shrinking automatically reducing a failing case to a minimal
   counterexample -- alongside a passing property and coverage statistics.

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
    line ()
  end
