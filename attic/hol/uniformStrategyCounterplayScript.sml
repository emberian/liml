Theory uniformStrategyCounterplay
Ancestors
 uniformStrategyGame dynamicGame residentDynamics list

(* A certificate for a failed policy includes an observer-independent enemy
   strategy. It can be run against the original game. Its actions depend
   only on the prefix reached so far; unused histories get a default. *)
Definition ugs_opponent_def:
  ugs_opponent hist [] = (λh. F) /\
  ugs_opponent hist (m::tr) =
    (case m of Arm b => (λh. if h = hist then b else ugs_opponent (b::hist) tr h)
             | Performed _ _ _ => (λh. F))
End

Theorem ugs_first_action[simp]:
  ugs_opponent hist (Arm b::tr) hist = b
Proof simp[ugs_opponent_def]
QED

Theorem ugs_opponent_tail:
  dg_play view pol (ugs_opponent (b::hist) tr) H g (b::hist) env s tr w r ==>
  dg_play view pol (ugs_opponent hist (Arm b::tr)) H g (b::hist) env s tr w r
Proof
  mp_tac (Q.INST [`e` |-> `ugs_opponent (b::hist) tr`] ugs_install_head) >>
  simp[ugs_opponent_def]
QED

Theorem ugs_certified_enemy:
  !g hist tr. ugs_run view pol H g hist env s tr w r ==>
  dg_play view pol (ugs_opponent hist tr) H g hist env s tr w r
Proof
  Induct >> rw[ugs_run_def] >> simp[dg_play_def] >>
  metis_tac[ugs_opponent_tail]
QED

Theorem ugs_replay_counter:
  ugs_counter view pol H g hist env s pay = SOME (tr,w,r) ==>
    ~pay tr w r /\ dg_play view pol (ugs_opponent hist tr) H g hist env s tr w r
Proof metis_tac[ugs_counter_play,ugs_forget_enemy,ugs_certified_enemy]
QED
