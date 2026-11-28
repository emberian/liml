signature vatHostLib =
sig
  include Abbrev

  (* host_prog_thms {tn, inn, bn, turn_cert, init_cert, boot_cert, prog_def}

     Run it at the end of a translation.  It reads the translator's current
     program state, so the declarations P are everything translated so far.

       tn, inn, bn   the CakeML names (mlstring terms) the translator gave
                     the turn function, the initial state and the boot
                     messages
       turn_cert     |- (ST --> STRING_TYPE -->
                           PAIR_TYPE ST (LIST_TYPE STRING_TYPE)) turn turn_v
       init_cert     |- ST init init_v
       boot_cert     |- LIST_TYPE STRING_TYPE boot boot_v
       prog_def      SOME (|- c = P) to have the results mention the
                     constant c, NONE to have them mention the list itself

     Returns, with no hypotheses:
       host_tree  |- host_tree turn init boot
                       (itree_semantics (host_prog P tn inn bn))
       vat_tree   |- vat_tree (itree_semantics (host_prog P tn inn bn))
       mrun       both halves of: vatNode's machine on the program is turn
                  folded over the journal *)
  val host_prog_thms :
    { tn : term, inn : term, bn : term,
      turn_cert : thm, init_cert : thm, boot_cert : thm,
      prog_def : thm option } ->
    { host_tree : thm, vat_tree : thm, mrun : thm }

  (* the declaration list of the translator's current program state *)
  val current_prog : unit -> term
end
