Theory directedTransport
Ancestors
  higherTransport directedBaseChange liveVat portView pair pred_set

(* A directed restriction is a partial map in each presentation. Its graph
   is a type of joint states (old endpoint, chosen present lift). Reversible
   generators act on each coordinate. They must also preserve and reflect
   the graph in order to transport the chosen reconstruction. *)
Definition lift_graph_def:
  lift_graph r A B c z <=>
    A c (FST z) /\ B c (SND z) /\ r c (SND z) = SOME (FST z)
End

Definition pair_action_def:
  pair_action u v e z = (u e (FST z), v e (SND z))
End

Definition respects_restriction_def:
  respects_restriction r A B dom cod u v <=>
    !e x y. lift_graph r A B (dom e) (x,y) ==>
      r (cod e) (v e y) = SOME (u e x)
End

Theorem reconstruction_frame:
  hframe A dom cod u d /\ hframe B dom cod v w /\
  respects_restriction r A B dom cod u v /\
  respects_restriction r A B cod dom d w ==>
  hframe (lift_graph r A B) dom cod (pair_action u v) (pair_action d w)
Proof
  simp[hframe_def,respects_restriction_def,lift_graph_def,FORALL_PROD,pair_action_def] >>
  metis_tac[]
QED

Theorem path_on_reconstruction_pair:
  !p backwards x y.
    hact (pair_action u v) (pair_action d w) backwards p (x,y) =
    (hact u d backwards p x,hact v w backwards p y)
Proof
  Induct >> rpt gen_tac >> Cases_on `backwards` >> simp[hact_def,pair_action_def]
QED

(* Formation and elimination for a pathover of chosen reconstructions. The
   old value and its witness move on the same base program; parallel
   endpoint paths may act differently on the witness. *)
Theorem reconstruction_pathover_components:
  hpathover (lift_graph r A B) dom cod (pair_action u v) (pair_action d w)
            p (x,y) (x',y') <=>
  r (hdom dom cod p) y = SOME x /\
  hpathover A dom cod u d p x x' /\ hpathover B dom cod v w p y y'
Proof
  simp[hpathover_def,path_on_reconstruction_pair,lift_graph_def] >> metis_tac[]
QED

(* Every path in the resident calculus takes all lifts of its chosen source
   to all lifts of the transported source. The inverse uses the SAME path in
   reverse. The set of lifts can have any cardinality, including zero. *)
Definition current_lifts_def:
  current_lifts r A B c x = {y | lift_graph r A B c (x,y)}
End

Theorem graph_forward_and_back:
  hframe (lift_graph r A B) dom cod (pair_action u v) (pair_action d w) /\ hpath_ok dom cod p ==>
  (!x y. lift_graph r A B (hdom dom cod p) (x,y) ==>
    lift_graph r A B (hcod dom cod p) (hact u d F p x,hact v w F p y) /\
    hact v w T p (hact v w F p y) = y) /\
  (!x y. lift_graph r A B (hcod dom cod p) (x,y) ==>
    lift_graph r A B (hdom dom cod p) (hact u d T p x,hact v w T p y) /\
    hact v w F p (hact v w T p y) = y)
Proof
  strip_tac >> drule_all hpath_forward_bij >>
  simp[FORALL_PROD,path_on_reconstruction_pair] >> metis_tac[]
QED

Theorem transport_reconstruction_fiber:
  hframe (lift_graph r A B) dom cod (pair_action u v) (pair_action d w) /\
  hframe A dom cod u d /\ A (hdom dom cod p) x /\ hpath_ok dom cod p ==>
  BIJ (hact v w F p) (current_lifts r A B (hdom dom cod p) x)
    (current_lifts r A B (hcod dom cod p) (hact u d F p x))
Proof
  strip_tac >>
  drule_all graph_forward_and_back >> strip_tac >>
  `hact u d T p (hact u d F p x) = x` by metis_tac[hpath_forward_bij] >>
  simp[BIJ_IFF_INV,current_lifts_def] >>
  qexists_tac `hact v w T p` >> metis_tac[]
QED

(* Higher cells align proof-carrying pairs as well as endpoints. A generator
   which only respects an observer's truth values cannot use this rule. *)
Theorem two_cell_transports_a_selected_lift:
  hframe (lift_graph r A B) dom cod (pair_action u v) (pair_action d w) /\
  hcell_ok dom cod l rr ok cell /\
  (!s. ok s ==> haligned (lift_graph r A B) dom cod
                        (pair_action u v) (pair_action d w) (l s) (rr s)) ==>
  (hpathover (lift_graph r A B) dom cod (pair_action u v) (pair_action d w)
      (hface dom cod l rr F cell) (x,y) (x',y') <=>
   hpathover (lift_graph r A B) dom cod (pair_action u v) (pair_action d w)
      (hface dom cod l rr T cell) (x,y) (x',y'))
Proof
  metis_tac[hcell_reindexes_pathovers]
QED

(* Concrete display with its two lifts over left. The old board is held
   fixed. A loop of the extended presentation can exchange those two lifts
   while projecting to the identity on every old observation. *)
Definition exchange_lifts_def:
  exchange_lifts (Old Lhs) = Arrival /\ exchange_lifts Arrival = Old Lhs /\
  exchange_lifts (Old Rhs) = Old Rhs
End

Theorem exchange_lift_laws:
  (!a. exchange_lifts (exchange_lifts a) = a) /\
  (!a. growth_side (exchange_lifts a) = growth_side a)
Proof
  conj_tac >> Cases >> simp[exchange_lifts_def,growth_side_def] >>
  Cases_on `s` >> simp[exchange_lifts_def,growth_side_def]
QED

Definition port_display_def:
  port_display = lift_graph (λ(c:unit) a. SOME (growth_side a)) (λc x. T) (λc y. T)
End

Theorem port_symmetry_frame:
  hframe port_display (λ(e:unit). ()) (λe. ())
    (pair_action (λe x. x) (λe y. exchange_lifts y))
    (pair_action (λe x. x) (λe y. exchange_lifts y))
Proof
  simp[port_display_def,hframe_def,FORALL_PROD,pair_action_def,lift_graph_def,exchange_lift_laws]
QED

Theorem hidden_loop_moves_chosen_lift:
  let up = pair_action (λ(e:unit) x. x) (λe y. exchange_lifts y) in
  let at_port = (λ(e:unit). ()) in
    hpathover port_display at_port at_port up up (HEdge ()) (Lhs,Old Lhs) (Lhs,Arrival) /\
    ~hpathover port_display at_port at_port up up (HId ()) (Lhs,Old Lhs) (Lhs,Arrival) /\
    hparallel at_port at_port (HEdge ()) (HId ())
Proof
  simp[LET_THM,hpathover_def,hpath_ok_def,hact_def,hparallel_def,hdom_def,hcod_def,
       hend_def,pair_action_def,lift_graph_def,port_display_def,growth_side_def,exchange_lifts_def]
QED

Theorem no_sound_cell_erases_hidden_loop:
  let up = pair_action (λ(e:unit) x. x) (λe y. exchange_lifts y) in
  let at_port = (λ(e:unit). ()) in
  (!s. ok s ==> haligned port_display at_port at_port up up (l s) (rr s)) ==>
  ~(?cell. hcell_ok at_port at_port l rr ok cell /\
           hface at_port at_port l rr F cell = HEdge () /\
           hface at_port at_port l rr T cell = HId ())
Proof
  simp[LET_THM] >>
  metis_tac[hcell_reindexes_pathovers,port_symmetry_frame,
            SIMP_RULE (srw_ss()) [LET_THM] hidden_loop_moves_chosen_lift]
QED

(* Conversely the left/right swap of the old screen cannot be a reversible
   motion of the grown screen over that same restriction. *)
Theorem old_swap_has_no_reversible_lift:
  ~(?f g. hframe (λ(c:unit) (x:addr). T) (λ(e:unit). ()) (λe. ()) f g /\
          (!a. growth_side (f () a) = flip_side (growth_side a)))
Proof
  strip_tac >>
  mp_tac marked_growth_breaks_old_swap >> simp[] >>
  qexists_tac `f ()` >> fs[hframe_def] >> conj_tac >- metis_tac[] >>
  simp[GSYM growth_side_is_actual_pull,opposite_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "directedTransport");
