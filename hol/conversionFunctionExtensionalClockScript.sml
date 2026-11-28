Theory conversionFunctionExtensionalClock
Ancestors
  conversionFunctionExtensional conversionFunctionExecution conversionFunctionValue conversionFunction
  conversionFunctionLink conversionFunctionLinkView conversionFunctionLinkSyntax
  conversionSource openImage list option pair arithmetic

(* Import checks the complete lexical environment, including functions
   captured inside other functions. Each admitted image can serve as both
   sides of a higher-order observation. *)
Theorem fce_received_self:
  (∀(v : 'a fc_value) A. fc_value_type v = SOME A ⇒ fce_rel A v v) ∧
  (∀(e : 'a fc_value list) G. fc_value_types e = SOME G ⇒ fce_env G e e)
Proof
  ho_match_mp_tac fc_value_induction >> rpt conj_tac
  >- simp[fc_value_type_def,fce_rel_def]
  >- simp[fc_value_type_def,fce_rel_def]
  >- (rw[fc_received_closure] >> simp[fce_rel_def,fc_apply_def] >>
      metis_tac[fce_env_cons,fce_fundamental])
  >- simp[fc_value_type_def]
  >> rw[fc_value_type_def,AllCaseEqs()] >> metis_tac[fce_env_cons]
QED

Theorem fce_value_reflexive:
  fc_infer G t = SOME A ∧ fce_env G env env ∧ fc_eval env t v ⇒ fce_rel A v v
Proof metis_tac[fce_fundamental,fc_eval_deterministic]
QED

Definition fce_observes_def:
  fce_observes env t read act pool st out ⇔
    ∃p. fc_eval env t (FCCode p) ∧ cfl_exec read act pool p st = out
End

(* Equality here includes the source clock address of every event, its
   input and output, remaining fuel, stops, refusals and the final cut. *)
Theorem fce_observer_clock:
  fc_infer (A::G) t = SOME FCScriptTy ∧ fce_rel A f g ∧ fce_env G l r ⇒
    (fce_observes (f::l) t read act pool st out ⇔
     fce_observes (g::r) t read act pool st out)
Proof
  strip_tac >> drule_all fce_script_observer >> strip_tac >>
  simp[fce_observes_def] >> metis_tac[fc_eval_deterministic,fc_value_11]
QED

Theorem fce_eta_clock:
  fc_infer ((FCArrow A B)::G) t = SOME FCScriptTy ∧
  fce_rel (FCArrow A B) f f ∧ fce_env G env env ⇒
    (fce_observes ((fce_eta A f)::env) t read act pool st out ⇔
     fce_observes (f::env) t read act pool st out)
Proof metis_tac[fce_observer_clock,fce_eta_left]
QED

Theorem fce_closed_eta_clock:
  fc_infer [] t = SOME (FCArrow A B) ∧ fc_eval [] t f ∧
  fc_infer [FCArrow A B] observer = SOME FCScriptTy ⇒
  (fce_observes [fce_eta A f] observer rd act pool st out ⇔
   fce_observes [f] observer rd act pool st out)
Proof metis_tac[fce_eta_clock,fce_env_empty,fce_value_reflexive]
QED

Theorem fce_received_eta_clock:
  fc_value_type f = SOME (FCArrow A B) ∧ fc_value_types env = SOME G ∧
  fc_infer (FCArrow A B::G) observer = SOME FCScriptTy ⇒
  (fce_observes ((fce_eta A f)::env) observer rd act pool st out ⇔
   fce_observes (f::env) observer rd act pool st out)
Proof metis_tac[fce_eta_clock,fce_received_self]
QED

(* A finite formation bound measures nesting of evaluation premises.
   Intensional image equality and this formation bound can distinguish eta. *)
Theorem fce_eta_formation_observed:
  let f = FCClosure FCAddrTy (FCVar 0) [];
      call = FCApp (FCVar 0) (FCAddr r)
  in f ≠ fce_eta FCAddrTy f ∧
     fc_run 2 [f] call = SOME (FCAddress r) ∧
     fc_run 2 [fce_eta FCAddrTy f] call = NONE ∧
     fc_run 3 [fce_eta FCAddrTy f] call = SOME (FCAddress r)
Proof EVAL_TAC
QED

(* Forming a script argument is pure. A body that ignores that argument
   takes zero clock steps. A body that sequences the resulting script with
   itself performs two, each over its predecessor's actual output. *)
Theorem fce_ignore_and_duplicate:
  let addr = CFRel CSNow;
      action = FCDo (FCAddr addr) op;
      discard = FCApp (FCLam FCScriptTy (FCScript CFStop)) action;
      twice = FCApp (FCLam FCScriptTy (FCSeq (FCVar 0) (FCVar 0))) action;
      st = <| cf_live := [0]; cf_path := []; cf_fuel := 2 |>;
      advance = (λ(live:num) origin op. INR (SUC live))
  in fce_observes [] discard read advance [] st (CFOK,st) ∧
     fce_observes [] twice read advance [] st
       (CFOK,<| cf_live := [2;1;0]; cf_path := [(addr,op,1,2);(addr,op,0,1)]; cf_fuel := 0 |>)
Proof
  simp[LET_THM,fce_observes_def] >> conj_tac
  >- (qexists_tac `CFStop` >> simp[cfl_exec_def] >>
      irule (Q.SPEC `5` fc_run_sound) >> EVAL_TAC) >>
  qexists_tac `CFNext (CFRel CSNow) op (CFNext (CFRel CSNow) op CFStop)` >>
  conj_tac >- (irule (Q.SPEC `5` fc_run_sound) >> EVAL_TAC) >>
  simp[cfl_exec_def,cfl_step_def,cfl_bind_def,cfl_lookup_def,cs_at_def,oi_fetch_def,LET_THM]
QED
