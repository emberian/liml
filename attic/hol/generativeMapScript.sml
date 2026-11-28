Theory generativeMap
Ancestors generativeFrame rich_list list arithmetic pair option

Definition gms_index_def:
  gms_index ([]:num list) i = 0n /\
  gms_index (a::m) 0 = a /\
  gms_index (a::m) (SUC i) = gms_index m i
End

Definition gms_lift_def:
  gms_lift m 0 = 0 /\
  gms_lift m (SUC i) = SUC (gms_index m i)
End

(* Ordinals count from the oldest binder. A reference in the full
   environment counts from the newest binder. Check BOTH endpoints of
   the owner edge, so a coincident numeric key cannot pay for a sibling. *)
Definition gms_owner_def:
  gms_owner (env:gf_slot list) id = LENGTH env - SUC id
End

Definition gms_aligned_def:
  gms_aligned env dst m (GFName id addr) (GFName id' addr') = T /\
  gms_aligned env dst m (GFTicket id addr w) (GFTicket id' addr' w') =
    (gf_at env (gms_owner env id) = SOME (GFName id addr) /\
     gf_at dst (gms_index m (gms_owner env id)) = SOME (GFName id' addr')) /\
  gms_aligned env dst m _ _ = F
End

Definition gms_fits_def:
  gms_fits env dst m <=>
    LENGTH m = LENGTH env /\
    EVERY (λi. case (gf_at env i,gf_at dst (gms_index m i)) of
       (SOME s,SOME t) => gms_aligned env dst m s t | _ => F) (COUNT_LIST (LENGTH env))
End

Definition gms_reindex_def:
  gms_reindex m suffix dstrows (k,p,d,c,h,path,rows) =
    (gms_index m k,gms_index m p,gms_lift m d,gms_lift m c,
     h:bool,(path:bool list) ++ suffix,dstrows:(num # num # num) list)
End

Definition gms_specialize_def:
  gms_specialize m suffix dstrows (k,p,d,c,h,path,rows) =
    case (gf_scope rows [],gf_scope dstrows []) of
      (SOME env,SOME dst) =>
        if IS_SOME (gf_compile env k p d c) /\ gms_fits env dst m /\
           IS_SOME (gf_compile dst (gms_index m k) (gms_index m p) (gms_lift m d) (gms_lift m c))
        then SOME (gms_reindex m suffix dstrows (k,p,d,c,h,path,rows)) else NONE
    | _ => NONE
End

Definition gms_audit_def:
  gms_audit fs (k,p,d,c,h,path:bool list,rows) =
    case gf_scope rows [] of NONE => [0n] | SOME env =>
    if ~IS_SOME (gf_compile env k p d c) then [0]
    else if EVERY (gf_paid fs (rq_bit h)) env then [12] else [2]
End

(* Evaluate a source selector in the receiving vat's substitution environment.
   The unreachable default lets closed terms use the same total list map as
   the CakeML implementation. Admissibility witnesses eliminate it below. *)
Definition gms_pull_def:
  gms_pull dst m = MAP (λi. THE (gf_at dst i)) m
End

Theorem gms_index_el:
  !i. i < LENGTH m ==> gms_index m i = EL i m
Proof Induct_on `m` >> simp[] >> Cases_on `i` >> simp[gms_index_def]
QED

Theorem gms_at_el:
  !i. gf_at env i = if i < LENGTH env then SOME (EL i env) else NONE
Proof Induct_on `env` >> simp[gf_at_def] >> Cases_on `i` >> simp[gf_at_def]
QED

Theorem gms_at_bound:
  gf_at env i = SOME s ==> i < LENGTH env
Proof rw[gms_at_el] >> gvs[]
QED

Theorem gms_fits_exact:
  gms_fits env dst m <=>
    LENGTH m = LENGTH env /\
    !i. i < LENGTH env ==> ?s t. gf_at env i = SOME s /\
      gf_at dst (gms_index m i) = SOME t /\ gms_aligned env dst m s t
Proof
  simp[gms_fits_def,EVERY_MEM,MEM_COUNT_LIST] >>
  eq_tac >> rw[] >> first_x_assum (qspec_then `i` mp_tac) >>
  simp[] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem gms_pull_at_some:
  !i. i < LENGTH m /\ gf_at dst (gms_index m i) = SOME slot ==>
      gf_at (gms_pull dst m) i = SOME slot
Proof
  Induct_on `m` >> simp[gms_pull_def] >> Cases_on `i` >>
  fs[gms_index_def,gf_at_def,gms_pull_def]
QED

Theorem gms_pull_at:
  gms_fits env dst m /\ i < LENGTH m ==>
  gf_at (gms_pull dst m) i = gf_at dst (gms_index m i)
Proof
  strip_tac >> fs[gms_fits_exact] >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
  metis_tac[gms_pull_at_some]
QED

Theorem gms_select_pull:
  gms_fits env dst m /\ k < LENGTH m /\ p < LENGTH m ==>
  gf_select (gms_pull dst m) k p = gf_select dst (gms_index m k) (gms_index m p)
Proof
  strip_tac >>
  `gf_at (gms_pull dst m) k = gf_at dst (gms_index m k)` by metis_tac[gms_pull_at] >>
  `gf_at (gms_pull dst m) p = gf_at dst (gms_index m p)` by metis_tac[gms_pull_at] >>
  simp[gf_select_def]
QED

Theorem gms_compile_bounds:
  gf_compile env k p d c = SOME plan ==>
  k < LENGTH env /\ p < LENGTH env /\ 0 < d /\ d <= LENGTH env /\ c <= LENGTH env
Proof
  Cases_on `d` >> Cases_on `c` >> simp[gf_compile_def] >>
  BasicProvers.every_case_tac >> gvs[gf_select_exact] >> imp_res_tac gms_at_bound >> rw[] >> decide_tac
QED

(* The callback may use the fresh reply or a captured ticket. The lifted
   map fixes the new variable in either case; no injectivity is assumed. *)
Theorem gms_compile_pull:
  gms_fits env dst m /\ gf_compile env k p d c = SOME old ==>
  gf_compile dst (gms_index m k) (gms_index m p) (gms_lift m d) (gms_lift m c) =
  gf_compile (gms_pull dst m) k p d c
Proof
  strip_tac >> imp_res_tac gms_compile_bounds >>
  `LENGTH m = LENGTH env` by fs[gms_fits_exact] >>
  Cases_on `d` >> Cases_on `c` >> gvs[gms_lift_def,gf_compile_def] >>
  metis_tac[gms_select_pull,gms_pull_at,LESS_EQ]
QED

Theorem gms_audit_exact:
  gms_audit fs (k,p,d,c,h,path,rows) = [12] <=>
  ?env plan. gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan /\
             EVERY (gf_paid fs (rq_bit h)) env
Proof Cases_on `gf_scope rows []` >> simp[gms_audit_def] >> Cases_on `gf_compile x k p d c` >> simp[] >> rw[]
QED
