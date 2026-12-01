(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: library functions supplied by other theories (LANGUAGE.md section 8,
  "prims").  A theory that has pure total functions for Res programs adds
  itself to this file's ancestors and to the two definitions below.  None
  are registered yet.
*)
Theory resExt
Ancestors
  mlstring integer resBase resSyntax
Libs
  preamble

(* NONE: no such function, or the arguments are not the values it takes *)
Definition ext_prim_def:
  ext_prim (f : mlstring) (vs : rv list) = (NONE : rv option)
End

(* the Res type of an added function, as text: «(int * int) -> str» *)
Definition ext_prim_ty_def:
  ext_prim_ty (f : mlstring) = (NONE : mlstring option)
End
