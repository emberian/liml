Theory fieldRegraftWalk
Ancestors
  dependentCoordinateProgram replyProtocol requestTransport openImage residentCalculus
  residentChecker list option pair pred_set arithmetic

Datatype:
  frw_transition = FRWBreak num |
    FRWField num (rp_code # num list) (rp_code # num list) ((num # num # num) list)
End

Datatype:
  frw_result = FRWMoved (num list) ((num # num # num) list) | FRWStop num num
End

Definition frw_address_def:
  frw_address vs RNat = [0n] /\
  frw_address vs (RGround r k) = [1;rc_eval (rq_env vs) r;rc_eval (rq_env vs) k]
End

Definition frw_head_def:
  frw_head (p,vs) = case rp_peek p vs of
    (RPValue A v,ds) => NONE | (RPField A q,ds) => SOME (A,q,ds)
End

(* A source field's natural number can depend on its absolute position, the
   two actual receipt words, the two currently selected field addresses, and
   both residual lexical environments. A map never gets future values. *)
Definition frw_one_def:
  frw_one prog idx oldR newR oldSt newSt x =
    case frw_head oldSt of NONE => FRWBreak 0
    | SOME (A,p,os) => case frw_head newSt of NONE => FRWBreak 1
    | SOME (B,q,ns) =>
      case dcp_eval prog [[x;idx];oldR;newR;frw_address (SND oldSt) A;
                          frw_address (SND newSt) B;SND oldSt;SND newSt] of
        NONE => FRWBreak 2
      | SOME y => FRWField y (p,x::SND oldSt) (q,y::SND newSt)
                    (ns ++ rp_field_facts (SND newSt) B y)
End

(* Preserve exactly the new support encountered along the selected route,
   including grounding of each received value; neither list is deduplicated. *)
Definition frw_prefix_def:
  frw_prefix ys ds (FRWMoved zs es) = FRWMoved (ys ++ zs) (ds ++ es) /\
  frw_prefix ys ds (FRWStop k why) = FRWStop k why
End

Definition frw_walk_def:
  frw_walk prog idx oldR newR oldSt newSt [] = FRWMoved [] [] /\
  frw_walk prog idx oldR newR oldSt newSt (x::xs) =
    case frw_one prog idx oldR newR oldSt newSt x of
      FRWBreak why => FRWStop idx why
    | FRWField y om nm ds => frw_prefix [y] ds (frw_walk prog (SUC idx) oldR newR om nm xs)
End

Theorem frw_head_step:
  rp_step st x = case frw_head st of NONE => NONE | SOME (A,q,ds) =>
    SOME ((q,x::SND st),ds ++ rp_field_facts (SND st) A x)
Proof
  PairCases_on `st` >> simp[rp_step_def,frw_head_def] >>
  Cases_on `rp_peek st0 st1` >> Cases_on `q` >> simp[]
QED

Theorem frw_one_field:
  frw_one prog idx oldR newR oldSt newSt x = FRWField y om nm ds <=>
  ?A p os B q ns. frw_head oldSt = SOME (A,p,os) /\ frw_head newSt = SOME (B,q,ns) /\
    dcp_eval prog [[x;idx];oldR;newR;frw_address (SND oldSt) A;frw_address (SND newSt) B;
                   SND oldSt;SND newSt] = SOME y /\
    om = (p,x::SND oldSt) /\ nm = (q,y::SND newSt) /\ ds = ns ++ rp_field_facts (SND newSt) B y
Proof simp[frw_one_def,AllCaseEqs(),PULL_EXISTS] >> metis_tac[]
QED

Theorem frw_one_step:
  frw_one prog idx oldR newR oldSt newSt x = FRWField y om nm ds ==>
  (?os. rp_step oldSt x = SOME (om,os)) /\ rp_step newSt y = SOME (nm,ds)
Proof simp[frw_one_field] >> strip_tac >> simp[frw_head_step]
QED

Theorem frw_one_stop:
  frw_one prog idx oldR newR oldSt newSt x = FRWBreak why <=>
  (frw_head oldSt = NONE /\ why = 0) \/
  (frw_head oldSt <> NONE /\ frw_head newSt = NONE /\ why = 1) \/
  (?A p os B q ns. frw_head oldSt = SOME (A,p,os) /\ frw_head newSt = SOME (B,q,ns) /\
   dcp_eval prog [[x;idx];oldR;newR;frw_address (SND oldSt) A;frw_address (SND newSt) B;
                  SND oldSt;SND newSt] = NONE /\ why = 2)
Proof
  simp[frw_one_def,AllCaseEqs(),PULL_EXISTS] >>
  Cases_on `frw_head oldSt` >> simp[] >> PairCases_on `x'` >> simp[] >> metis_tac[]
QED

Theorem frw_prefix_moved:
  frw_prefix ys ds r = FRWMoved zs es <=>
  ?ws fs. r = FRWMoved ws fs /\ zs = ys ++ ws /\ es = ds ++ fs
Proof Cases_on `r` >> simp[] >> simp[frw_prefix_def] >> metis_tac[]
QED

Theorem frw_cons_moved:
  frw_walk prog idx oldR newR oldSt newSt (x::xs) = FRWMoved ys ds <=>
  ?y om nm h t es. frw_one prog idx oldR newR oldSt newSt x = FRWField y om nm h /\
    frw_walk prog (SUC idx) oldR newR om nm xs = FRWMoved t es /\ ys = y::t /\ ds = h ++ es
Proof
  Cases_on `frw_one prog idx oldR newR oldSt newSt x` >> simp[frw_walk_def,frw_prefix_moved] >> metis_tac[]
QED

Theorem frw_moved_sound:
  !past idx oldSt newSt ys ds. frw_walk prog idx oldR newR oldSt newSt past = FRWMoved ys ds ==>
    LENGTH ys = LENGTH past /\
    (?ol os. rp_walk oldSt past = SOME (ol,os)) /\ (?nl. rp_walk newSt ys = SOME (nl,ds))
Proof
  Induct >- simp[frw_walk_def,rp_walk_def] >> rpt gen_tac >> simp[frw_cons_moved] >>
  strip_tac >> gvs[] >> imp_res_tac frw_one_step >>
  first_x_assum (drule_then strip_assume_tac) >> simp[rp_walk_def] >> metis_tac[]
QED

(* Regraft computes only a candidate prefix. Admitting it at a cut is
   equivalent to providing the exact destination walk's ordered demands. *)
Theorem frw_prefix_at_cut:
  frw_walk prog idx oldR newR oldSt newSt past = FRWMoved ys ds ==>
  ?nl. rp_walk newSt ys = SOME (nl,ds) /\
       !fs rest. rp_receive (rc_admits fs) newSt (ys ++ rest) =
         if set ds SUBSET set fs then rp_receive (rc_admits fs) nl rest else NONE
Proof metis_tac[frw_moved_sound,rp_resume_at_cut]
QED

Theorem frw_one_identity:
  rp_step oldSt x = SOME (om,os) /\ rp_step newSt x = SOME (nm,ns) ==>
  frw_one (DCPField 0 0) idx oldR newR oldSt newSt x = FRWField x om nm ns
Proof
  simp[frw_head_step,AllCaseEqs(),PULL_EXISTS] >> strip_tac >> gvs[] >>
  simp[frw_one_def,dcp_eval_def,oi_fetch_def]
QED

Theorem frw_identity:
  !past idx oldSt newSt ol os nl ns.
  rp_walk oldSt past = SOME (ol,os) /\ rp_walk newSt past = SOME (nl,ns) ==>
  frw_walk (DCPField 0 0) idx oldR newR oldSt newSt past = FRWMoved past ns
Proof
  Induct >- simp[rp_walk_def,frw_walk_def] >> rpt gen_tac >>
  simp[rp_walk_def,AllCaseEqs(),PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  simp[frw_cons_moved] >> qexistsl_tac [`mid`,`mid'`,`ds'`,`es'`] >> simp[] >> metis_tac[frw_one_identity]
QED

Theorem frw_identity_exact:
  frw_walk (DCPField 0 0) idx oldR newR oldSt newSt past = FRWMoved past ns <=>
  (?ol os. rp_walk oldSt past = SOME (ol,os)) /\ (?nl. rp_walk newSt past = SOME (nl,ns))
Proof metis_tac[frw_identity,frw_moved_sound]
QED
