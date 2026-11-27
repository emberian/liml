Theory dynamicCarry
Ancestors
  residentDynamics dynamicTraceSplit higherTransport carryAlgebra list pair

(* A cut admits a subgraph of interpretations. A path-back is an actual
   term, so its action on dependent evidence may distinguish two loops. *)
Definition dc_within_def:
  dc_within worlds d c (HId x) = worlds x /\
  dc_within worlds d c (HEdge e) = (worlds (d e) /\ worlds (c e)) /\
  dc_within worlds d c (HInv p) = dc_within worlds d c p /\
  dc_within worlds d c (HSeq p q) = (dc_within worlds d c p /\ dc_within worlds d c q)
End
Definition dc_path_def:
  dc_path worlds d c p x y <=>
    hpath_ok d c p /\ hdom d c p = x /\ hcod d c p = y /\ dc_within worlds d c p
End
Theorem dc_id[simp]:
  dc_path worlds d c (HId x) y z <=> worlds x /\ x = y /\ x = z
Proof
  simp[dc_path_def,dc_within_def,hpath_ok_def,hdom_def,hcod_def,hend_def] >> metis_tac[]
QED
Theorem dc_path_endpoints:
  !p b. dc_within worlds d c p ==> worlds (hend d c b p)
Proof
  Induct >> rw[dc_within_def,hend_def] >> metis_tac[]
QED
Theorem dc_seq:
  dc_path worlds d c (HSeq p q) x z <=>
    ?y. dc_path worlds d c p x y /\ dc_path worlds d c q y z
Proof
  simp[dc_path_def,dc_within_def,hpath_ok_def,hdom_def,hcod_def,hend_def] >> metis_tac[]
QED

(* A restriction maps edges as well as objects; that extra operation is
   necessary to move the inner witness beta back to the earlier cut. *)
Definition dc_map_def:
  dc_map f g (HId x) = HId (f x) /\ dc_map f g (HEdge e) = HEdge (g e) /\
  dc_map f g (HInv p) = HInv (dc_map f g p) /\
  dc_map f g (HSeq p q) = HSeq (dc_map f g p) (dc_map f g q)
End
Definition dc_graph_def:
  dc_graph d c f g <=> !e. d (g e) = f (d e) /\ c (g e) = f (c e)
End
Theorem dc_map_end:
  !p b. dc_graph d c f g ==> hend d c b (dc_map f g p) = f (hend d c b p)
Proof
  Induct >> rw[dc_graph_def,hend_def,dc_map_def]
QED
Theorem dc_map_ok:
  !p. dc_graph d c f g /\ hpath_ok d c p ==> hpath_ok d c (dc_map f g p)
Proof
  Induct >> simp[dc_map_def,hpath_ok_def,hdom_def,hcod_def] >> metis_tac[dc_map_end]
QED
Theorem dc_map_within:
  !p. dc_graph d c f g /\ (!x. bb x ==> aa (f x)) /\ dc_within bb d c p ==>
      dc_within aa d c (dc_map f g p)
Proof
  Induct >> simp[dc_map_def,dc_within_def,dc_graph_def] >> metis_tac[]
QED
Theorem dc_map_typed:
  dc_graph d c f g /\ (!x. bb x ==> aa (f x)) /\ dc_path bb d c p x y ==>
  dc_path aa d c (dc_map f g p) (f x) (f y)
Proof
  simp[dc_path_def,hdom_def,hcod_def] >> metis_tac[dc_map_ok,dc_map_within,dc_map_end]
QED

(* Each receipt interprets a restriction from the later interpretation to
   the earlier one. The composite processes the most recent restriction
   first. Distinct tags of DAlt are possible arguments, even for two skips. *)
Definition dc_back_def:
  dc_back a [] x = x /\ dc_back a (h::t) x = a h (dc_back a t x)
End
Theorem dc_back_append:
  !t u x. dc_back a (t ++ u) x = dc_back a t (dc_back a u x)
Proof
  Induct >> simp[dc_back_def]
QED
Theorem dc_back_graph:
  !t. (!m. dc_graph d c (a m) (b m)) ==> dc_graph d c (dc_back a t) (dc_back b t)
Proof
  Induct >> simp[dc_graph_def,dc_back_def] >> fs[dc_graph_def] >> metis_tac[]
QED
Definition dc_fiber_def:
  dc_fiber aa bb d c f x y k <=> bb y /\ dc_path aa d c k (f y) x
End
Definition dc_modal_def:
  dc_modal H p env s worlds d c a x t w v y k <=>
    drun H p env s t w (Returned v) /\ dc_fiber (worlds s) (worlds w) d c (dc_back a t) x y k
End
Definition dc_cut_def:
  dc_cut H p q env s t m v u w z <=>
    drun H p env s t m (Returned v) /\ drun H q (v::env) m u w (Returned z)
End
Theorem dc_bind_fiber:
  dc_modal H (DBind p q) env s worlds d c a x tr w z y gamma <=>
  ?t m v u. dc_cut H p q env s t m v u w z /\ tr = t ++ u /\
    dc_fiber (worlds s) (worlds w) d c (λy. dc_back a t (dc_back a u y)) x y gamma
Proof
  simp[dc_modal_def,run_bind,dc_cut_def,dc_fiber_def] >> metis_tac[dc_back_append]
QED

Definition dc_join_def:
  dc_join f g (b,alpha,z,beta) = (z,HSeq (dc_map f g beta) alpha)
End
Definition dc_factor_def:
  dc_factor h (z,gamma) = (h z,gamma,z,HId (h z))
End
Definition dc_staged_def:
  dc_staged aa bb cc d c f h x (b,alpha,z,beta) <=>
    dc_fiber aa bb d c f x b alpha /\ dc_fiber bb cc d c h b z beta
End
Theorem dc_join_typed:
  dc_staged aa bb cc d c f h x stage /\ dc_graph d c f g /\ (!y. bb y ==> aa (f y)) ==>
  dc_fiber aa cc d c (λy. f (h y)) x (FST (dc_join f g stage)) (SND (dc_join f g stage))
Proof
  PairCases_on `stage` >> simp[dc_staged_def,dc_fiber_def,dc_join_def,dc_seq] >>
  metis_tac[dc_map_typed]
QED
Theorem dc_factor_typed:
  dc_fiber aa cc d c (λy. f (h y)) x z gamma /\ bb (h z) ==>
  dc_staged aa bb cc d c f h x (dc_factor h (z,gamma))
Proof
  simp[dc_fiber_def,dc_factor_def,dc_staged_def]
QED

Definition dc_cell_def:
  dc_cell d c l r allow h p q <=>
    hcell_ok d c l r allow h /\ hface d c l r F h = p /\ hface d c l r T h = q
End
(* An isomorphism of the middle observation carries two commuting triangles.
   The actual temporal split stays fixed. Its intermediate observation may
   change. Components compare by a path and explicit 2-cells. *)
Definition dc_middle_def:
  dc_middle bb d c f g l r allow (b,alpha,z,beta) (b',alpha',z',beta') i h j <=>
    z = z' /\ dc_path bb d c i b b' /\
    dc_cell d c l r allow h alpha (HSeq (dc_map f g i) alpha') /\
    dc_cell d c l r allow j (HSeq beta i) beta'
End
Theorem dc_direct_roundtrip:
  dc_fiber aa cc d c (λy. f (h y)) x z gamma ==>
    FST (dc_join f g (dc_factor h (z,gamma))) = z /\
    dc_cell d c l r allow (HLUnit gamma)
      (SND (dc_join f g (dc_factor h (z,gamma)))) gamma
Proof
  simp[dc_fiber_def,dc_factor_def,dc_join_def,dc_map_def,dc_path_def,
       dc_cell_def,hcell_ok_def,hface_def]
QED
Theorem dc_staged_roundtrip:
  dc_graph d c f g /\ (!y. bb y ==> aa (f y)) /\ dc_staged aa bb cc d c f h x (b,alpha,z,beta) ==>
  dc_middle bb d c f g l r allow
    (dc_factor h (dc_join f g (b,alpha,z,beta))) (b,alpha,z,beta)
    beta (HRefl (HSeq (dc_map f g beta) alpha)) (HLUnit beta)
Proof
  rw[dc_middle_def,dc_factor_def,dc_join_def,dc_staged_def,dc_fiber_def,
     dc_cell_def,hcell_ok_def,hface_def,hpath_ok_def] >>
  fs[dc_path_def,hdom_def,hcod_def] >> metis_tac[dc_map_end,dc_map_ok]
QED

(* Transport a dependent value backwards along the comparison. Restricting
   the family to the middle chart acts on evidence by the image of an edge.
   This computes the same payload in direct and staged interpretations. *)
Theorem dc_action_map:
  !p b x. hact up down b (dc_map f g p) x =
          hact (λe. up (g e)) (λe. down (g e)) b p x
Proof
  Induct >> rw[hact_def,dc_map_def]
QED
Theorem dc_dependent_payload:
  hact up down T (SND (dc_join f g (b,alpha,z,beta))) value =
  hact (λe. up (g e)) (λe. down (g e)) T beta (hact up down T alpha value)
Proof
  simp[dc_join_def,hact_def,dc_action_map]
QED
Theorem dc_payload_well_typed:
  hframe fam d c up down /\ dc_fiber aa bb d c f a y gamma /\ fam a v ==>
  fam (f y) (hact up down T gamma v)
Proof
  rw[dc_fiber_def,dc_path_def] >> metis_tac[hpath_forward_bij]
QED
Theorem dc_change_comparison:
  hframe fam d c up down /\ (!u. allowed u ==> haligned fam d c up down (l u) (r u)) /\
  dc_cell d c l r allowed h p q /\ hdom d c p = hdom d c q /\
  hcod d c p = hcod d c q /\ fam (hcod d c p) value ==>
  hact up down T p value = hact up down T q value
Proof
  strip_tac >>
  `hparallel d c p q` by (fs[dc_cell_def] >> metis_tac[hcell_parallel]) >>
  `haligned fam d c up down p q` by (fs[dc_cell_def] >> metis_tac[hcell_sound]) >>
  `fam (hdom d c p) (hact up down T p value) /\
   hact up down F p (hact up down T p value) = value`
    by metis_tac[hpath_forward_bij,hparallel_def] >>
  `hact up down F q (hact up down T p value) = value` by metis_tac[haligned_def] >>
  metis_tac[hpath_forward_bij,hparallel_def]
QED


Theorem dc_bind_introduction:
  dc_modal H p env s worlds d c a x t m v b alpha /\
  dc_modal H q (v::env) m worlds d c a b u w z y beta /\
  dc_graph d c (dc_back a t) (dc_back g t) /\ (!j. worlds m j ==> worlds s (dc_back a t j)) ==>
  dc_modal H (DBind p q) env s worlds d c a x (t ++ u) w z y
    (HSeq (dc_map (dc_back a t) (dc_back g t) beta) alpha)
Proof
  simp[dc_modal_def,run_bind,dc_fiber_def,dc_seq,dc_back_append] >>
  metis_tac[dc_map_typed]
QED

Theorem dc_bind_elimination:
  dc_modal H (DBind p q) env s worlds d c a x tr w z y gamma /\
  (!t m v u. dc_cut H p q env s t m v u w z /\ worlds w y ==> worlds m (dc_back a u y)) ==>
  ?t m v u. tr = t ++ u /\
    dc_modal H p env s worlds d c a x t m v (dc_back a u y) gamma /\
    dc_modal H q (v::env) m worlds d c a (dc_back a u y) u w z y (HId (dc_back a u y)) /\
    dc_cell d c l r allowed (HLUnit gamma)
      (HSeq (dc_map (dc_back a t) (dc_back g t) (HId (dc_back a u y))) gamma) gamma
Proof
  simp[dc_bind_fiber,dc_cut_def,dc_modal_def,run_bind,dc_fiber_def,dc_cell_def,
       dc_map_def,hcell_ok_def,hface_def,dc_path_def,dc_within_def,hpath_ok_def,
       hdom_def,hcod_def,hend_def,dc_back_append] >> metis_tac[]
QED


(* Recover the cut from an ordinary flat receipt. parse_trace returns the
   unconsumed suffix and the actual lexical result of the first program.
   No search for an intermediate execution, or Hilbert choice, is involved. *)
Definition dc_unpack_def:
  dc_unpack H p env s a tr y gamma =
    case parse_trace H p env s tr of
      SOME (u,m,Returned v) => SOME (m,v,u,dc_factor (dc_back a u) (y,gamma))
    | _ => NONE
End
Theorem dc_flat_cut_unique:
  dc_modal H (DBind p q) env s worlds d c a x tr w z y gamma ==>
  ?!split. bind_cut H p q env s tr w (Returned z) split
Proof
  simp[dc_modal_def] >> metis_tac[successful_bind_has_unique_cut]
QED
Theorem dc_unpack_flat_execution:
  dc_cut H p q env s t m v u w z ==>
  dc_unpack H p env s a (t ++ u) y gamma =
      SOME (m,v,u,dc_back a u y,gamma,y,HId (dc_back a u y))
Proof
  rw[dc_cut_def] >>
  `parse_trace H p env s (t ++ u) = SOME (u,m,Returned v)` by metis_tac[parse_actual_run] >>
  simp[dc_unpack_def,dc_factor_def]
QED

(* Sections may inspect comparison witnesses. Pullback along join/factor
   round-trips on a section exactly when that section respects the respective
   direct unitor or the staged change of middle. Indexed result predicates
   permit a genuinely dependent family of answer evidence. *)
Definition dc_section_def:
  dc_section domain result choose <=> !point. domain point ==> result point (choose point)
End
Theorem dc_section_pulls_to_stages:
  dc_section (λ(z,k). dc_fiber aa cc d c (λy. f (h y)) x z k) result choose /\
  dc_graph d c f g /\ (!y. bb y ==> aa (f y)) ==>
  dc_section (dc_staged aa bb cc d c f h x)
    (λstage value. result (dc_join f g stage) value) (λstage. choose (dc_join f g stage))
Proof
  rw[dc_section_def] >>
  `dc_fiber aa cc d c (λy. f (h y)) x (FST (dc_join f g stage)) (SND (dc_join f g stage))`
    by metis_tac[dc_join_typed] >>
  qpat_x_assum `!point. _` (qspec_then `dc_join f g stage` mp_tac) >>
  Cases_on `dc_join f g stage` >> gvs[]
QED
Theorem dc_section_direct_roundtrip:
  dc_fiber aa cc d c (λy. f (h y)) x z gamma /\
  (!k gamma'. dc_cell d c l r allow k gamma' gamma ==>
     choose (z,gamma') = choose (z,gamma)) ==>
  choose (dc_join f g (dc_factor h (z,gamma))) = choose (z,gamma)
Proof
  strip_tac >>
  `FST (dc_join f g (dc_factor h (z,gamma))) = z /\
   dc_cell d c l r allow (HLUnit gamma) (SND (dc_join f g (dc_factor h (z,gamma)))) gamma`
   by metis_tac[dc_direct_roundtrip] >>
  Cases_on `dc_join f g (dc_factor h (z,gamma))` >> gvs[] >> metis_tac[]
QED
Theorem dc_section_staged_roundtrip:
  dc_staged aa bb cc d c f h x stage /\ dc_graph d c f g /\ (!y. bb y ==> aa (f y)) /\
  (!stage' i k j. dc_middle bb d c f g l r allow stage' stage i k j ==>
     choose stage' = choose stage) ==>
  choose (dc_factor h (dc_join f g stage)) = choose stage
Proof
  PairCases_on `stage` >> metis_tac[dc_staged_roundtrip]
QED

(* A protocol may demand different evidence at every returned trace, final
   world, result, later observation and path-back. Its section returns actual
   evidence. The decoder routes a composite request to the staged section. *)
Definition dc_program_section_def:
  dc_program_section H p env s worlds d c a x obligation choose <=>
    !tr w z y k. dc_modal H p env s worlds d c a x tr w z y k ==>
      obligation tr w z y k (choose tr w z y k)
End
Definition dc_assemble_def:
  dc_assemble H p env s a step tr w z y gamma =
    case dc_unpack H p env s a tr y gamma of
      NONE => NONE
    | SOME (m,v,u,stage) => SOME (step tr m v u w z stage)
End
Theorem dc_assemble_executes:
  dc_cut H p q env s t m v u w z ==>
  dc_assemble H p env s a step (t ++ u) w z y gamma =
  SOME (step (t ++ u) m v u w z (dc_back a u y,gamma,y,HId (dc_back a u y)))
Proof
  rw[dc_cut_def] >>
  `parse_trace H p env s (t ++ u) = SOME (u,m,Returned v)` by metis_tac[parse_actual_run] >>
  simp[dc_assemble_def,dc_unpack_def,dc_factor_def]
QED

Theorem dc_bind_program_section:
  (!t m v u w z y. dc_cut H p q env s t m v u w z /\ worlds w y ==>
     worlds m (dc_back a u y)) /\
  (!t m v u w z b alpha y beta.
     dc_modal H p env s worlds d c a x t m v b alpha /\
     dc_modal H q (v::env) m worlds d c a b u w z y beta ==>
     obligation (t ++ u) w z y (HSeq (dc_map (dc_back a t) (dc_back g t) beta) alpha)
       (step (t ++ u) m v u w z (b,alpha,y,beta))) /\
  (!tr w z y k k' cell data.
     dc_cell d c l r allow cell k' k /\ obligation tr w z y k' data ==>
     obligation tr w z y k data) ==>
  dc_program_section H (DBind p q) env s worlds d c a x
    (λtr w z y k out. ?data. out = SOME data /\ obligation tr w z y k data)
    (dc_assemble H p env s a step)
Proof
  rw[dc_program_section_def] >>
  `?t m v u. tr = t ++ u /\
    dc_modal H p env s worlds d c a x t m v (dc_back a u y) k /\
    dc_modal H q (v::env) m worlds d c a (dc_back a u y) u w z y (HId (dc_back a u y)) /\
    dc_cell d c l r allow (HLUnit k)
      (HSeq (dc_map (dc_back a t) (dc_back g t) (HId (dc_back a u y))) k) k`
       by (irule dc_bind_elimination >> simp[] >> metis_tac[]) >>
  gvs[] >>
  `dc_cut H p q env s t m v u w z`
    by (fs[dc_cut_def,dc_modal_def] >> metis_tac[]) >>
  `dc_assemble H p env s a step (t ++ u) w z y k =
    SOME (step (t ++ u) m v u w z (dc_back a u y,k,y,HId (dc_back a u y)))`
    by metis_tac[dc_assemble_executes] >>
  simp[] >> metis_tac[]
QED

Theorem dc_identity_recovers_strict_fiber:
  dc_modal H p env s worlds d c a x t w v y (HId x) <=>
    drun H p env s t w (Returned v) /\ worlds s x /\
    y IN carry_fiber (λy. if worlds w y then SOME (dc_back a t y) else NONE) x
Proof
  rw[dc_modal_def,dc_fiber_def,carry_fiber_def] >> eq_tac >> rw[] >> gvs[]
QED

(* At one graph with a reversible generator looping at 0, the left receipt's
   restriction collapses the two interpretations (0 and 1); the right receipt
   preserves their distinction. The same left receipt and destination admit
   two comparison paths with observably different action on Boolean payloads. *)
Definition dc_twice_def:
  dc_twice = DAlt (DReturn (DLit 7)) (DReturn (DLit 7))
End
Definition dc_chart_def:
  dc_chart m (n:num) = if m = Arm F then 0 else n
End
Theorem dc_loops_only:
  !k. hpath_ok (λe:unit. 0n) (λe:unit. 0n) k ==>
      hdom (λe:unit. 0n) (λe:unit. 0n) k = hcod (λe:unit. 0n) (λe:unit. 0n) k
Proof
  Induct >> rw[hpath_ok_def,hdom_def,hcod_def,hend_def] >> fs[hdom_def,hcod_def] >> metis_tac[]
QED
Theorem dc_branch_growth_and_monodromy:
  let d = (λe:unit. 0n); worlds = (λs:unit n:num. n < 2);
      run = dc_modal H dc_twice [] () worlds d d dc_chart 0 in
    run [Arm F] () 7 0 (HId 0) /\ run [Arm F] () 7 1 (HId 0) /\
    run [Arm F] () 7 1 (HEdge ()) /\
    hact (λe:unit b. ~b) (λe:unit b. ~b) T (HId 0n) T <>
      hact (λe:unit b. ~b) (λe:unit b. ~b) T (HEdge ():(unit,num) hpath) T /\
    run [Arm T] () 7 0 (HId 0) /\ (!k. ~run [Arm T] () 7 1 k)
Proof
  simp[LET_THM,dc_modal_def,dc_twice_def,run_alt,drun_def,dexec_def,dget_def,dprefix_def,dprefixes_def,
       dc_fiber_def,dc_back_def,dc_chart_def,dc_path_def,hdom_def,hcod_def,
       hend_def,hpath_ok_def,dc_within_def,hact_def] >>
  metis_tac[dc_loops_only,hdom_def,hcod_def,numLib.DECIDE ``0n <> 1``]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n) (DB.thms "dynamicCarry");
