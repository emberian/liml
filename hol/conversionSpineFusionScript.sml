Theory conversionSpineFusion
Ancestors rich_list list option pair sum arithmetic

(* An observer sees the present cut before supplying an input. The resident
   decoder supplies both the visible event and the optional residual frame.
   Pending, refusal (with its reason), and a receipt may thus have distinct
   observations. A retryable refusal may retain a frame. *)
Definition csf_trace_def:
  csf_trace cut step s [] = [INL (cut s)] /\
  csf_trace cut step s (i::rest) =
    INL (cut s) :: INR (FST (step s i)) ::
    case SND (step s i) of NONE => [] | SOME t => csf_trace cut step t rest
End

Definition csf_equivalent_def:
  csf_equivalent cut step s cut' step' t <=>
    !inputs. csf_trace cut step s inputs = csf_trace cut' step' t inputs
End

Definition csf_law_def:
  csf_law cut step cut' step' R s t <=>
    cut s = cut' t /\ !i. FST (step s i) = FST (step' t i) /\
      OPTREL R (SND (step s i)) (SND (step' t i))
End

Definition csf_bisim_def:
  csf_bisim cut step cut' step' R <=>
    !s t. R s t ==> csf_law cut step cut' step' R s t
End

Theorem csf_unfold:
  csf_equivalent cut step s cut' step' t <=>
  csf_law cut step cut' step'
    (λx y. csf_equivalent cut step x cut' step' y) s t
Proof
  simp[csf_equivalent_def,csf_law_def] >> eq_tac
  >- (strip_tac >>
      conj_tac >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[csf_trace_def]) >>
      gen_tac >> first_x_assum (fn h =>
        assume_tac (Q.SPEC `[i]` h) >>
        assume_tac (Q.GEN `w` (Q.SPEC `i::w` h))) >>
      Cases_on `SND (step s i)` >> Cases_on `SND (step' t i)` >> fs[csf_trace_def]) >>
  strip_tac >> Cases >> simp[csf_trace_def] >>
  first_x_assum (qspec_then `h` mp_tac) >>
  Cases_on `SND (step s h)` >> Cases_on `SND (step' t h)` >> simp[]
QED

Theorem csf_bisim_sound:
  csf_bisim cut step cut' step' R ==>
  !inputs s t. R s t ==> csf_trace cut step s inputs = csf_trace cut' step' t inputs
Proof
  strip_tac >> Induct >> rpt strip_tac >>
  `csf_law cut step cut' step' R s t` by metis_tac[csf_bisim_def] >>
  fs[csf_law_def,csf_trace_def] >> first_x_assum (qspec_then `h` mp_tac) >>
  Cases_on `SND (step s h)` >> Cases_on `SND (step' t h)` >> simp[]
QED

Theorem csf_bisimulation:
  csf_equivalent cut step s cut' step' t <=>
  ?R. R s t /\ csf_bisim cut step cut' step' R
Proof
  eq_tac
  >- (strip_tac >> qexists_tac `λx y. csf_equivalent cut step x cut' step' y` >>
      simp[csf_bisim_def] >> metis_tac[csf_unfold]) >>
  metis_tac[csf_equivalent_def,csf_bisim_sound]
QED

(* Only the frame components are followed here. The same input history can
   reach different private frames in the two implementations. *)
Definition csf_reach_def:
  csf_reach step s inputs =
    FOLDL (λst i. OPTION_BIND st (λx. SND (step x i))) (SOME s) inputs
End

Theorem csf_reach_nil[simp]:
  csf_reach step s [] = SOME s
Proof simp[csf_reach_def]
QED

Theorem csf_reach_snoc:
  csf_reach step s (inputs ++ [i]) =
    OPTION_BIND (csf_reach step s inputs) (λx. SND (step x i))
Proof simp[csf_reach_def,FOLDL_APPEND]
QED

Definition csf_reached_def:
  csf_reached step s step' t x y <=>
    ?inputs. csf_reach step s inputs = SOME x /\ csf_reach step' t inputs = SOME y
End

Theorem csf_reached_entry:
  csf_reached step s step' t s t
Proof simp[csf_reached_def] >> qexists_tac `[]` >> simp[]
QED

Theorem csf_reached_next:
  csf_reached step s step' t x y /\
  SND (step x i) = SOME u /\ SND (step' y i) = SOME v ==>
  csf_reached step s step' t u v
Proof
  simp[csf_reached_def] >> strip_tac >> qexists_tac `inputs ++ [i]` >>
  simp[csf_reach_snoc]
QED

Theorem csf_reach_related:
  csf_bisim cut step cut' step' R /\ R s t ==>
  !inputs. OPTREL R (csf_reach step s inputs) (csf_reach step' t inputs)
Proof
  strip_tac >> ho_match_mp_tac SNOC_INDUCT >> simp[SNOC_APPEND,csf_reach_snoc] >>
  gen_tac >> Cases_on `csf_reach step s inputs` >> Cases_on `csf_reach step' t inputs` >>
  simp[] >> metis_tac[csf_bisim_def,csf_law_def]
QED

(* This condition compares exactly the first observable divergence. There
   is no premise about unrelated states, and the two residual layouts and
   state types need not agree. *)
Definition csf_local_def:
  csf_local cut step s cut' step' t <=>
    !x y. csf_reached step s step' t x y ==>
      cut x = cut' y /\ !i. FST (step x i) = FST (step' y i) /\
        (IS_SOME (SND (step x i)) <=> IS_SOME (SND (step' y i)))
End

Theorem csf_exact:
  csf_equivalent cut step s cut' step' t <=> csf_local cut step s cut' step' t
Proof
  eq_tac
  >- (simp[csf_bisimulation] >> strip_tac >> rw[csf_local_def,csf_reached_def] >>
      `R x y` by metis_tac[csf_reach_related,OPTREL_THM] >>
      `csf_law cut step cut' step' R x y` by metis_tac[csf_bisim_def] >>
      fs[csf_law_def] >> first_x_assum (qspec_then `i` mp_tac) >>
      Cases_on `SND (step x i)` >> Cases_on `SND (step' y i)` >> simp[]) >>
  strip_tac >> simp[csf_bisimulation] >> qexists_tac `csf_reached step s step' t` >>
  simp[csf_reached_entry,csf_bisim_def,csf_law_def] >> rpt gen_tac >> strip_tac >>
  fs[csf_local_def] >> first_x_assum (qspecl_then [`s'`,`t'`] mp_tac) >> simp[] >>
  strip_tac >> gen_tac >> first_x_assum (qspec_then `i` mp_tac) >>
  Cases_on `SND (step s' i)` >> Cases_on `SND (step' t' i)` >> simp[] >>
  metis_tac[csf_reached_next]
QED

Definition csf_divergence_def:
  csf_divergence cut step s cut' step' t inputs <=>
    ?x y. csf_reach step s inputs = SOME x /\ csf_reach step' t inputs = SOME y /\
      (cut x <> cut' y \/ ?i. FST (step x i) <> FST (step' y i) \/
        IS_SOME (SND (step x i)) <> IS_SOME (SND (step' y i)))
End

(* A failed fusion has a finite experiment of minimum prefix length, even
   for infinite alphabets and state spaces. It ends at a pair of live frames.
   The cut or a single next response exposes the difference there. *)
Theorem csf_shortest:
  ~csf_equivalent cut step s cut' step' t <=>
  ?pre. csf_divergence cut step s cut' step' t pre /\
    !past. csf_divergence cut step s cut' step' t past ==> LENGTH pre <= LENGTH past
Proof
  `~csf_equivalent cut step s cut' step' t <=>
    ?pre. csf_divergence cut step s cut' step' t pre` by
    (simp[csf_exact,csf_local_def,csf_divergence_def,csf_reached_def] >> metis_tac[]) >>
  metis_tac[WOP_measure]
QED

Theorem csf_trans:
  csf_equivalent c f s d g t /\ csf_equivalent d g t e h u ==>
  csf_equivalent c f s e h u
Proof metis_tac[csf_equivalent_def]
QED

(* A client can choose its next input, change its own private memory, or
   stop after inspecting the complete transcript through the present cut. *)
Definition csf_client_def:
  csf_client cut step decide 0 s memory hist = hist ++ [INL (cut s)] /\
  csf_client cut step decide (SUC n) s memory hist =
    let seen = hist ++ [INL (cut s)] in
    case decide memory seen of NONE => seen | SOME (i,newmem) =>
      let seen' = seen ++ [INR (FST (step s i))] in
      case SND (step s i) of NONE => seen' | SOME t =>
        csf_client cut step decide n t newmem seen'
End

Theorem csf_adaptive_sound:
  !n s t memory hist.
    csf_equivalent cut step s cut' step' t ==>
    csf_client cut step decide n s memory hist =
    csf_client cut' step' decide n t memory hist
Proof
  Induct >> rpt gen_tac >> disch_then (assume_tac o ONCE_REWRITE_RULE [csf_unfold]) >>
  fs[csf_law_def,csf_client_def,LET_THM] >>
  Cases_on `decide memory (hist ++ [INL (cut' t)])` >> simp[] >>
  PairCases_on `x` >> simp[] >> first_x_assum (qspec_then `x0` mp_tac) >>
  Cases_on `SND (step s x0)` >> Cases_on `SND (step' t x0)` >> simp[]
QED

Definition csf_script_def:
  csf_script [] seen = NONE /\ csf_script (i::rest) seen = SOME (i,rest)
End

Theorem csf_client_script:
  !inputs s hist. csf_client cut step csf_script (LENGTH inputs) s inputs hist =
                  hist ++ csf_trace cut step s inputs
Proof
  Induct >> simp[csf_client_def,csf_script_def,csf_trace_def,LET_THM] >>
  rpt gen_tac >> Cases_on `SND (step s h)` >> simp[]
QED

(* List memory is sufficient for completeness because it can hold a fixed
   input experiment. Soundness above allows any type of client memory. *)
Theorem csf_adaptive_exact:
  csf_equivalent cut step s cut' step' t <=>
  !decide n (memory:'i list).
    csf_client cut (step:'s -> 'i -> 'o # 's option) decide n s memory [] =
    csf_client cut' step' decide n t memory []
Proof
  eq_tac >- metis_tac[csf_adaptive_sound] >>
  strip_tac >> simp[csf_equivalent_def] >> gen_tac >>
  first_x_assum (qspecl_then [`csf_script`,`LENGTH inputs`,`inputs`] mp_tac) >>
  simp[csf_client_script]
QED
