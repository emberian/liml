Theory exportEncoding
Ancestors fromSexp simpleSexpParse list pair
Libs preamble

(* The release compiler consumes this PEG followed by sexplist sexpdec. *)
Definition serialize_kernel_def:
  serialize_kernel decls = print_sexp (listsexp (MAP decsexp decls))
End

Theorem serialize_kernel_roundtrip:
  OPTION_BIND (parse_sexp (MAP (λc. (c,unknown_loc)) (serialize_kernel ds)))
              (sexplist sexpdec) = SOME ds
Proof
  simp[serialize_kernel_def] >>
  qabbrev_tac `sx = listsexp (MAP decsexp ds)` >>
  `valid_sexp sx` by (unabbrev_all_tac >> irule listsexp_valid >>
                        simp[EVERY_MAP,EVERY_MEM]) >>
  `parse_sexp (MAP (λc. (c,unknown_loc)) (print_sexp sx)) = SOME sx` by
    (irule parse_print >> simp[MAP_MAP_o, combinTheory.o_DEF]) >>
  simp[Abbr `sx`]
QED
