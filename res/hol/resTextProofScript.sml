(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the round trip of the concrete syntax.  Specification only: nothing
  here is derived or run.
*)
Theory resTextProof
Ancestors
  mlstring integer resBase resSyntax resText
Libs
  preamble

(* The syntax the parser produces: labels explicit, records sorted, one or
   no constructor argument, the sugared forms in their desugared shape.
   wf_syntax is the image of the parser. *)
Definition wf_syntax_def:
  wf_syntax e ⇔ ∃s. parse_exp s = (e, «»)
End

Theorem parse_pp_exp:
  ∀e. wf_syntax e ⇒ parse_exp (pp_item e) = (e, «»)
Proof
  (* UNBUILT.  The statement is a retraction: printing a parsed term and
     parsing again gives the term.  Proof plan: (1) characterise wf_syntax
     inductively (a predicate on rexp, proved equal to the image by induction
     on the depth bound one way and by exhibiting pp_item e the other);
     (2) lex_text (pp_item e) is the token list tokens_of e, by induction on
     e, using that pp separates words by spaces and that esc is inverted by
     lex_str; (3) each p_X on (tokens_of_X l e ++ rest) returns (e, rest)
     when rest does not start with a token that extends X at level l and the
     depth bound is at least the size of e times the number of levels: the
     40 * LENGTH ts + 400 of pfuel.  Run on every program under res/programs
     by `ressim roundtrip`, which is the test that found the grammar's
     ambiguities; it is not a proof. *)
  cheat
QED

Theorem parse_pp_items:
  ∀ds. EVERY wf_syntax ds ∧ ¬NULL ds ⇒ parse_items (pp_prog ds) = (ds, «»)
Proof
  cheat
QED
