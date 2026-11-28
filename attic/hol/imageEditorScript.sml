Theory imageEditor
Ancestors
  arithmetic list option pair sum

(* A frame is exactly the information the editor is allowed to see at a
   reached cut. A missing transition cannot be traversed. A grant refusal
   may itself be an observable frame when the source machine exposes it. *)
Definition ie_view_def:
  ie_view step frame s [] = SOME (frame s) /\
  ie_view step frame s (a::rest) =
    case step s a of NONE => NONE | SOME u => ie_view step frame u rest
End

(* An editor may stop with a result or choose a next action and private
   state on the basis of the frame it sees now. Zero budget still allows
   inspection of the current frame. *)
Definition ie_client_def:
  ie_client 0 step frame edit s c =
    (case edit c (frame s) of INL r => SOME r | INR next => NONE) /\
  ie_client (SUC n) step frame edit s c =
    (case edit c (frame s) of INL r => SOME r | INR (a,d) =>
       case step s a of NONE => NONE | SOME u => ie_client n step frame edit u d)
End

Definition ie_probe_def:
  ie_probe [] obs = INL obs /\
  ie_probe (a::rest) obs = INR (a,rest)
End

Theorem ie_probe_executes:
  !word n s. LENGTH word <= n ==>
    ie_client n step frame ie_probe s word = ie_view step frame s word
Proof
  Induct >> Cases_on `n` >> simp[ie_client_def,ie_probe_def,ie_view_def] >>
  rpt gen_tac >> strip_tac >> BasicProvers.every_case_tac >> simp[]
QED

Definition ie_agree_def:
  ie_agree n allowed l fl x r fr y <=>
    !w. LENGTH w <= n /\ EVERY allowed w ==>
      ie_view l fl x w = ie_view r fr y w
End

Triviality ie_here:
  ie_agree n allowed l fl x r fr y ==> fl x = fr y
Proof
  rw[ie_agree_def] >> pop_assum (mp_tac o Q.SPEC `[]`) >> simp[ie_view_def]
QED

Triviality ie_child_exists:
  ie_agree (SUC n) allowed l fl x r fr y /\ allowed a ==>
    (IS_SOME (l x a) <=> IS_SOME (r y a))
Proof
  rw[ie_agree_def] >> first_x_assum (mp_tac o Q.SPEC `[a]`) >>
  Cases_on `l x a` >> Cases_on `r y a` >> simp[ie_view_def]
QED

Triviality ie_child_agree:
  ie_agree (SUC n) allowed l fl x r fr y /\ allowed a /\
  l x a = SOME z /\ r y a = SOME v ==>
    ie_agree n allowed l fl z r fr v
Proof
  rw[ie_agree_def] >> first_x_assum (mp_tac o Q.SPEC `a::w`) >> simp[ie_view_def]
QED

Theorem ie_client_ext:
  !n x y c. ie_agree n allowed l fl x r fr y /\
    (!i obs a j. edit i obs = INR (a,j) ==> allowed a) ==>
    ie_client n l fl edit x c = ie_client n r fr edit y c
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  `fl x = fr y` by metis_tac[ie_here] >>
  simp[ie_client_def] >>
  Cases_on `edit c (fr y)` >> simp[] >>
  rename1 `INR branch` >> PairCases_on `branch` >> simp[] >>
  `allowed branch0` by metis_tac[] >>
  imp_res_tac ie_child_exists >>
  Cases_on `l x branch0` >> Cases_on `r y branch0` >> gvs[] >>
  metis_tac[ie_child_agree]
QED

Definition ie_local_probe_def:
  ie_local_probe allowed [] obs = INL obs /\
  ie_local_probe allowed (a::rest) obs =
    if allowed a then INR (a,rest) else INL obs
End

Triviality ie_local_probe_allowed:
  ie_local_probe allowed xs obs = INR (a,j) ==> allowed a
Proof Cases_on `xs` >> simp[ie_local_probe_def] >> rw[] >> gvs[]
QED

Theorem ie_local_probe_executes:
  !word n s. LENGTH word <= n /\ EVERY allowed word ==>
    ie_client n step frame (ie_local_probe allowed) s word = ie_view step frame s word
Proof
  Induct >> Cases_on `n` >> simp[ie_client_def,ie_local_probe_def,ie_view_def] >>
  rpt gen_tac >> strip_tac >> BasicProvers.every_case_tac >> gvs[]
QED

(* List-valued private control is already a complete testing class.
   ie_client_ext works for arbitrary private state and result types. *)
Theorem ie_full_abstraction:
  ie_agree n (allowed:'a -> bool) l (fl:'s -> 'b) x r fr y <=>
    !edit (c:'a list).
      (!i obs a j. edit i obs = INR (a,j) ==> allowed a) ==>
      (ie_client n l fl edit x c : 'b option) = ie_client n r fr edit y c
Proof
  eq_tac >- metis_tac[ie_client_ext] >>
  strip_tac >> rw[ie_agree_def] >>
  first_x_assum (qspecl_then [`ie_local_probe allowed`,`w`] mp_tac) >>
  simp[ie_local_probe_executes] >> metis_tac[ie_local_probe_allowed]
QED
