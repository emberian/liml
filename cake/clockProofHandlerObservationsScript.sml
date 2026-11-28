Theory clockProofHandlerObservations
Ancestors clockProofDegreeTranslation clockProofDegree circleTransport wordWorkerResult ml_translator
Libs preamble

(* The representation witnesses are independent of the compiler-assigned
   datatype stamps. Every signed integer and every program has an ML value. *)
Triviality signed_representation:
  ?pack. IsTypeRep pack CT_INT_TYPE
Proof
  `!x. ?v. CT_INT_TYPE x v` by
    (Cases >> simp[CT_INT_TYPE_def,NUM_def,INT_def]) >>
  metis_tac[IsTypeRep_def,SKOLEM_THM]
QED

Triviality signed_unique:
  !k l v. CT_INT_TYPE k v /\ CT_INT_TYPE l v ==> k = l
Proof
  Cases >> Cases >> simp[CT_INT_TYPE_def,NUM_def,INT_def]
QED

Theorem cpt_program_represented:
  !p. ?v. CPT_PROGRAM_TYPE p v
Proof Induct >> simp[CPT_PROGRAM_TYPE_def] >> metis_tac[]
QED

Theorem cpt_install_inhabited:
  ?cl. (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) cl
Proof
  mp_tac (Q.INST [`p` |-> `p`] cpt_installed) >>
  rw[AppReturns_def] >>
  qspec_then `p` strip_assume_tac cpt_program_represented >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[] >>
  disch_then (qspec_then `[]` strip_assume_tac) >> metis_tac[]
QED

Theorem cpt_signed_represented:
  !k. ?v. CT_INT_TYPE k v
Proof metis_tac[signed_representation,IsTypeRep_def]
QED

Theorem cpt_signed_handler_exact:
  (CT_INT_TYPE --> CT_INT_TYPE) f cl ==>
  (AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE out) <=> f k = out)
Proof metis_tac[worker_application_exact,signed_unique,signed_representation]
QED

Theorem cpt_handler_exact:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) cl ==>
  (AppReturns (CT_INT_TYPE k) cl (CT_INT_TYPE out) <=> cpt_apply p k = out)
Proof MATCH_ACCEPT_TAC cpt_signed_handler_exact
QED

(* Observe only the output of the installed closure on later inputs. No
   observer gets access to the stored program or a returned degree tag. *)
Theorem cpt_handlers_equivalent:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) f /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply q) g ==>
  ((!k out. AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE out) <=>
            AppReturns (CT_INT_TYPE k) g (CT_INT_TYPE out)) <=>
   cpt_degree p = cpt_degree q)
Proof metis_tac[cpt_handler_exact,cpt_complete]
QED

Theorem cpt_handlers_compose:
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply p) f /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply q) g /\
  (CT_INT_TYPE --> CT_INT_TYPE) (cpt_apply (cpt_feed p q)) fg ==>
  (AppReturns (CT_INT_TYPE k) fg (CT_INT_TYPE out) <=>
   ?mid. AppReturns (CT_INT_TYPE k) f (CT_INT_TYPE mid) /\
         AppReturns (CT_INT_TYPE mid) g (CT_INT_TYPE out))
Proof metis_tac[cpt_handler_exact,cpt_composition]
QED
