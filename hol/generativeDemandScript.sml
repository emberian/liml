Theory generativeDemand
Ancestors generativeDemandSyntax generativeScopeOwnership generativeFrame
          list pair option arithmetic

(* Keys 0 and 1 have different answer families (Bool and Unit). Both
   carry the sole raw token 0. The stored number represents its warrant. *)
Definition gd_warrant_def:
  gd_warrant k w <=> (k = 0n /\ w <= 1n) \/ (k = 1 /\ w = 0)
End
Definition gd_slot_ok_def:
  gd_slot_ok (GFName i k) = (k <= 1) /\
  gd_slot_ok (GFTicket i k w) = gd_warrant k w
End
Definition gd_select_def:
  gd_select env k p =
    case gf_select env k p of NONE => NONE | SOME (i,a,w) =>
      if gd_warrant a w then SOME (i,a,w) else NONE
End
Theorem gd_select_iff:
  gd_select env k p = SOME (i,a,w) <=>
  gf_select env k p = SOME (i,a,w) /\ gd_warrant a w
Proof
  Cases_on `gf_select env k p` >> simp[gd_select_def] >>
  PairCases_on `x` >> simp[] >> metis_tac[]
QED
Theorem gd_select_exact:
  gd_select env k p = SOME (i,a,w) <=>
  gf_at env k = SOME (GFName i a) /\ gf_at env p = SOME (GFTicket i a w) /\
  gd_warrant a w
Proof simp[gd_select_iff,gf_select_exact,CONJ_ASSOC]
QED

(* 'supply' extends the block's original environment. The transient
   incoming ticket belongs to 'enter' alone. *)
Definition gd_supply_def:
  gd_supply env k w =
    GFTicket (LENGTH env) k w :: GFName (LENGTH env) k :: env
End
Definition gd_enter_def:
  gd_enter env i k w = GFTicket i k w :: env
End

(* Check every operand and every continuation before publishing an issue.
   Zero is inhabited in both families and witnesses the shape of the
   incoming ticket while checking the as-yet unanswered demand. *)
Definition gd_check_def:
  gd_check block parent env (GDDemand k p ways) =
    (block /\
     case gd_select env k p of NONE => F | SOME (i,a,w) =>
       gd_check F env (gd_enter env i a 0) ways) /\
  gd_check block parent env (GDFinish k p) =
    (~block /\ IS_SOME (gd_select env k p)) /\
  gd_check block parent env (GDFollow k p rest) =
    (~block /\
     case gd_select env k p of NONE => F | SOME (i,a,w) =>
       gd_check T (gd_supply parent a w) (gd_supply parent a w) rest) /\
  gd_check block parent env (GDInspect k p y n) =
    (~block /\ IS_SOME (gd_select env k p) /\
     gd_check F parent env y /\ gd_check F parent env n)
End

Datatype:
  gd_state = GDBad | GDRevoked
           | GDAsk num (gf_slot list) num num num gd_tree
           | GDRead num (gf_slot list) (gf_slot list) num num gd_tree gd_tree
           | GDDone num num num
End

Definition gd_issue_def:
  gd_issue c env (GDDemand k p ways) =
    (case gd_select env k p of NONE => GDBad | SOME (i,a,w) =>
       GDAsk c env i a w ways) /\
  gd_issue c env _ = GDBad
End
Definition gd_route_def:
  gd_route c parent env (GDFinish k p) =
    (case gd_select env k p of NONE => GDBad | SOME (i,a,w) =>
       GDDone c a w) /\
  gd_route c parent env (GDFollow k p rest) =
    (case gd_select env k p of NONE => GDBad | SOME (i,a,w) =>
       gd_issue c (gd_supply parent a w) rest) /\
  gd_route c parent env (GDInspect k p y n) =
    (case gd_select env k p of NONE => GDBad | SOME (i,a,w) =>
       GDRead c parent env a w y n) /\
  gd_route c parent env (GDDemand k p ways) = GDBad
End
Definition gd_start_def:
  gd_start rows home tree =
    case gf_scope rows [] of NONE => GDBad | SOME env =>
      if home <= 1 /\ EVERY gd_slot_ok env /\ gd_check T env env tree
      then gd_issue home env tree else GDBad
End

(* A grant table is local to the receiver. The read event supplies only
   Unit. The bit comes from read-bit installed on the selected paid value.
   For an ordinary delivery the independent warrant is checked against
   the request key, and the physical site changes to that key. *)
Definition gd_step_def:
  gd_step grants (GDAsk c parent i a old ways) (tag,raw,answer) =
    (if tag = 0n /\ raw = 0n /\ gd_warrant a answer then
       gd_route a parent (gd_enter parent i a answer) ways else GDBad) /\
  gd_step grants (GDRead c parent env a w y n) (tag,raw,unit) =
    (if tag <> 1 \/ raw <> 0 \/ unit <> 0 then GDBad
     else if MEM (c,a,w) grants then
       gd_route c parent env (if a = 0 /\ w = 1 then y else n)
     else GDRevoked) /\
  gd_step grants GDBad event = GDBad /\
  gd_step grants GDRevoked event = GDRevoked /\
  gd_step grants (GDDone c a w) event = GDBad
End
Definition gd_replay_def:
  gd_replay grants s [] = s /\
  gd_replay grants s (e::es) = gd_replay grants (gd_step grants s e) es
End
Definition gd_observe_def:
  gd_observe GDBad = [0n] /\
  gd_observe GDRevoked = [2] /\
  gd_observe (GDAsk c parent i a w ways) = [6;c;a;0;w] /\
  gd_observe (GDRead c parent env a w y n) = [7;c;a;0;w] /\
  gd_observe (GDDone c a w) = [8;c;a;0;w]
End

Theorem gd_replay_append:
  !es s. gd_replay g s (es ++ more) = gd_replay g (gd_replay g s es) more
Proof Induct >> simp[gd_replay_def]
QED
Theorem gd_replay_bad[simp]:
  !es. gd_replay g GDBad es = GDBad
Proof Induct >> simp[gd_replay_def,gd_step_def,FORALL_PROD]
QED
Theorem gd_replay_revoked[simp]:
  !es. gd_replay g GDRevoked es = GDRevoked
Proof Induct >> simp[gd_replay_def,gd_step_def,FORALL_PROD]
QED
Theorem gd_replay_done[simp]:
  gd_replay g (GDDone c a w) es = GDDone z b v <=>
    es = [] /\ c = z /\ a = b /\ w = v
Proof Cases_on `es` >> simp[gd_replay_def,gd_step_def] >> PairCases_on `h` >> simp[gd_step_def]
QED

Theorem gd_fresh_binding:
  gd_select (gd_supply env a w) (SUC 0) 0 =
    if gd_warrant a w then SOME (LENGTH env,a,w) else NONE
Proof PURE_REWRITE_TAC [gd_select_def,gd_supply_def,gf_select_def,gf_at_def] >> simp[]
QED
Theorem gd_supply_lexical:
  gf_lexical env ==> gf_lexical (gd_supply env a w)
Proof rw[gd_supply_def] >> irule gf_lexical_ticket >>
  conj_tac >- simp[gf_lexical_name] >> qexists_tac `0` >> simp[gf_at_def]
QED
Theorem gd_fresh_ordinal:
  gf_lexical env /\ gf_at env k = SOME (GFName i a) ==> i < LENGTH env
Proof simp[gf_lexical_def] >> rpt strip_tac >>
  first_x_assum (drule_then assume_tac) >> decide_tac
QED
Theorem gd_supply_shift:
  gd_select (gd_supply env a w) (SUC (SUC k)) (SUC (SUC p)) = gd_select env k p
Proof simp[gd_supply_def,gd_select_def,gf_select_def,gf_at_def]
QED
Theorem gd_foreign_owner:
  gf_at env k = SOME (GFName i a) /\ gf_at env p = SOME (GFTicket j a w) /\ i <> j ==>
  gd_select env k p = NONE
Proof simp[gd_select_def,gf_select_def]
QED
Theorem gd_independent_reply:
  gd_warrant a reply ==>
  gd_step grants (GDAsk c env i a old ways) (0,0,reply) =
    gd_route a env (gd_enter env i a reply) ways
Proof simp[gd_step_def]
QED
Theorem gd_refuse_delivery:
  tag <> 0 \/ raw <> 0 \/ ~gd_warrant a reply ==>
  gd_step grants (GDAsk c env i a w ways) (tag,raw,reply) = GDBad
Proof rw[gd_step_def]
QED
Theorem gd_read_refusal:
  ~MEM (c,a,w) grants ==>
  gd_replay grants (GDRead c parent env a w y n) ((1,0,0)::more) = GDRevoked
Proof simp[gd_step_def,gd_replay_def]
QED
Theorem gd_read_cannot_inject_bit:
  unit <> 0 ==>
  gd_step grants (GDRead c parent env a w y n) (1,0,unit) = GDBad
Proof simp[gd_step_def]
QED

Theorem gd_replay_singleton:
  gd_replay grants state [event] = gd_step grants state event
Proof simp[gd_replay_def]
QED

(* A source play is defined directly on the syntax. It carries an
   independent dependent answer for each demand, consumes a Unit permit
   for each inspect, and ends at exactly one return. *)
Definition gd_plays_def:
  (gd_plays grants block parent env c (GDDemand k p ways) events result <=>
    block /\ ?i a old answer more.
      gd_select env k p = SOME (i,a,old) /\ gd_warrant a answer /\
      events = (0n,0n,answer)::more /\
      gd_plays grants F env (gd_enter env i a answer) a ways more result) /\
  (gd_plays grants block parent env c (GDFinish k p) events result <=>
    ~block /\ events = [] /\ ?i a w.
      gd_select env k p = SOME (i,a,w) /\ result = (c,a,w)) /\
  (gd_plays grants block parent env c (GDFollow k p rest) events result <=>
    ~block /\ ?i a w. gd_select env k p = SOME (i,a,w) /\
      gd_plays grants T (gd_supply parent a w) (gd_supply parent a w) c rest events result) /\
  (gd_plays grants block parent env c (GDInspect k p y n) events result <=>
    ~block /\ ?i a w more. gd_select env k p = SOME (i,a,w) /\
       MEM (c,a,w) grants /\ events = (1n,0n,0n)::more /\
       (if a = 0 /\ w = 1 then gd_plays grants F parent env c y more result
        else gd_plays grants F parent env c n more result))
End

Theorem gd_ask_play:
  gd_replay g (GDAsk c env i a old ways) events = GDDone z b v <=>
  ?answer more. events = (0,0,answer)::more /\ gd_warrant a answer /\
    gd_replay g (gd_route a env (gd_enter env i a answer) ways) more = GDDone z b v
Proof
  Cases_on `events` >> simp[gd_replay_def] >> PairCases_on `h` >>
  simp[gd_step_def] >> IF_CASES_TAC >> gvs[] >> metis_tac[]
QED
Theorem gd_read_play:
  gd_replay g (GDRead c parent env a w y n) events = GDDone z b v <=>
  ?more. events = (1,0,0)::more /\ MEM (c,a,w) g /\
    (if a = 0 /\ w = 1 then gd_replay g (gd_route c parent env y) more = GDDone z b v
     else gd_replay g (gd_route c parent env n) more = GDDone z b v)
Proof
  Cases_on `events` >> simp[gd_replay_def] >> PairCases_on `h` >>
  simp[gd_step_def] >> rpt IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem gd_source_play_exact:
  !tree block parent env c events z b v.
  gd_plays g block parent env c tree events (z,b,v) <=>
  gd_replay g (if block then gd_issue c env tree else gd_route c parent env tree) events =
    GDDone z b v
Proof
  Induct >> rpt gen_tac >> Cases_on `block` >>
  simp[gd_plays_def,gd_issue_def,gd_route_def] >>
  BasicProvers.every_case_tac >> gvs[gd_ask_play,gd_read_play] >> metis_tac[]
QED

Theorem gd_received_play_exact:
  gd_replay grants (gd_start rows home tree) events = GDDone c a w <=>
  ?env. gf_scope rows [] = SOME env /\ home <= 1 /\ EVERY gd_slot_ok env /\
        gd_check T env env tree /\ gd_plays grants T env env home tree events (c,a,w)
Proof
  simp[gd_start_def,gd_source_play_exact] >>
  BasicProvers.every_case_tac >> gvs[]
QED

(* The exact lexical indices of GenerativeBranchRouting.source. *)
Definition gd_example_rows_def:
  gd_example_rows = [(0n,0n,0n);(1,0,0);(0,0,1);(1,0,0)]
End
Definition gd_example_tree_def:
  gd_example_tree = GDDemand 3 2
    (GDInspect 4 0 (GDFinish 2 1)
       (GDFollow 4 3 (GDDemand 1 0 (GDFinish 2 0))))
End
Definition gd_example_grants_def:
  gd_example_grants = [(0n,0n,0n);(0,0,1)]
End
Theorem gd_example_direct:
  gd_observe (gd_replay gd_example_grants (gd_start gd_example_rows 0 gd_example_tree)
    [(0,0,1);(1,0,0)]) = [8;0;1;0;0]
Proof EVAL_TAC
QED
Theorem gd_example_outstanding:
  gd_observe (gd_replay gd_example_grants (gd_start gd_example_rows 0 gd_example_tree)
    [(0,0,0);(1,0,0)]) = [6;0;0;0;0]
Proof EVAL_TAC
QED
Theorem gd_example_second_reply:
  gd_warrant 0 b ==>
  gd_observe (gd_replay gd_example_grants (gd_start gd_example_rows 0 gd_example_tree)
    [(0,0,0);(1,0,0);(0,0,b)]) = [8;0;0;0;b]
Proof
  rpt strip_tac >> `b = 0 \/ b = 1` by fs[gd_warrant_def] >> gvs[] >> EVAL_TAC
QED
Theorem gd_example_cut_revoked:
  gd_observe (gd_replay [(0,0,1)] (gd_start gd_example_rows 0 gd_example_tree)
    [(0,0,0);(1,0,0);(0,0,1)]) = [2]
Proof EVAL_TAC
QED
