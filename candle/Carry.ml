(* Standalone HOL Light statements for Candle. Each restriction maps a
   newer address to an older address. A terminal address belongs to the
   saved address's carry fiber exactly when its restriction is the latter. *)

let vat_carries = new_definition
  `vat_carries (restrict:B->A) (saved:A) (terminal:B) <=>
   restrict terminal = saved`;;

let VAT_CARRY_COMPOSE = prove
  (`!(f:B->A) (g:C->B) saved terminal.
      (?middle. vat_carries g middle terminal /\ vat_carries f saved middle)
      <=> vat_carries (\z. f (g z)) saved terminal`,
   REPEAT GEN_TAC THEN REWRITE_TAC [vat_carries] THEN EQ_TAC THENL
    [DISCH_THEN (CHOOSE_THEN (CONJUNCTS_THEN2 SUBST1_TAC ACCEPT_TAC));
     DISCH_TAC THEN EXISTS_TAC `(g:C->B) terminal` THEN ASM_REWRITE_TAC []]);;

(* Graph relations also represent partial restrictions: an undefined input
   has no outgoing edge. A single-valued newer edge makes the intermediate
   address of every successful two-edge carry unique. *)

let vat_rel_comp = new_definition
  `vat_rel_comp (r:B->A->bool) (s:C->B->bool) terminal saved <=>
   ?middle. s terminal middle /\ r middle saved`;;

let VAT_PARTIAL_CARRY_FACTOR = prove
  (`!(r:B->A->bool) (s:C->B->bool).
      (!z b b'. s z b /\ s z b' ==> b = b') ==>
      !terminal saved. vat_rel_comp r s terminal saved <=>
        ?middle. s terminal middle /\ r middle saved /\
                 (!other. s terminal other ==> other = middle)`,
   REPEAT GEN_TAC THEN DISCH_THEN (LABEL_TAC "single") THEN REPEAT GEN_TAC THEN
   REWRITE_TAC [vat_rel_comp] THEN EQ_TAC THENL
    [DISCH_THEN (X_CHOOSE_THEN `middle:B` STRIP_ASSUME_TAC) THEN
     EXISTS_TAC `middle:B` THEN ASM_REWRITE_TAC [] THEN
     X_GEN_TAC `other:B` THEN DISCH_TAC THEN
     USE_THEN "single" (fun th ->
       MATCH_MP_TAC (SPECL [`terminal:C`; `other:B`; `middle:B`] th)) THEN
     ASM_REWRITE_TAC [];
     DISCH_THEN (X_CHOOSE_THEN `middle:B` STRIP_ASSUME_TAC) THEN
     EXISTS_TAC `middle:B` THEN ASM_REWRITE_TAC []]);;

(* Addresses are selectors. The three named projections encode Old Lhs,
   Old Rhs, and Arrival. Swapping permutes the two old projections.
   Growth sends Arrival to Old Lhs and fixes both old projections. *)

let vat_lhs = new_definition
  `vat_lhs = (\(l:bool) (r:bool) (a:bool). l)`;;
let vat_rhs = new_definition
  `vat_rhs = (\(l:bool) (r:bool) (a:bool). r)`;;
let vat_arrival = new_definition
  `vat_arrival = (\(l:bool) (r:bool) (a:bool). a)`;;

let vat_idle = new_definition `vat_idle (x:A) = x`;;
let vat_swap = new_definition
  `vat_swap (x:bool->bool->bool->bool) = (\l r a. x r l a)`;;
let vat_grow = new_definition
  `vat_grow (x:bool->bool->bool->bool) = (\l r (a:bool). x l r l)`;;

let VAT_ADDRESS_TABLE = prove
  (`vat_swap vat_lhs = vat_rhs /\ vat_swap vat_rhs = vat_lhs /\
    vat_swap vat_arrival = vat_arrival /\ vat_grow vat_lhs = vat_lhs /\
    vat_grow vat_rhs = vat_rhs /\ vat_grow vat_arrival = vat_lhs`,
   REWRITE_TAC [vat_swap; vat_grow; vat_lhs; vat_rhs; vat_arrival]);;

(* The arguments here use chronological order. In either three-step route
   the first post-departure address is the restriction along steps 3, 2. *)

let vat_start = new_definition `vat_start e1 e2 e3 z = e1 (e2 (e3 z))`;;
let vat_first_after = new_definition `vat_first_after e2 e3 z = e2 (e3 z)`;;

let VAT_SAME_RESTRICTION = prove
  (`!z. vat_start vat_idle vat_idle vat_grow z =
        vat_start vat_swap vat_swap vat_grow z`,
   REWRITE_TAC [vat_start; vat_idle; vat_swap; vat_grow]);;

let VAT_FIRST_AFTER = prove
  (`vat_carries (vat_start vat_idle vat_idle vat_grow) vat_lhs vat_arrival /\
    vat_carries (vat_start vat_swap vat_swap vat_grow) vat_lhs vat_arrival /\
    vat_first_after vat_idle vat_grow vat_arrival = vat_lhs /\
    vat_first_after vat_swap vat_grow vat_arrival = vat_rhs`,
   REWRITE_TAC [vat_carries; vat_start; vat_first_after; vat_idle;
                vat_swap; vat_grow; vat_lhs; vat_rhs; vat_arrival]);;

let VAT_DISTINCT_FIRST_AFTER = prove
  (`~(vat_first_after vat_idle vat_grow vat_arrival =
      vat_first_after vat_swap vat_grow vat_arrival)`,
   DISCH_THEN (MP_TAC o AP_TERM `\(x:bool->bool->bool->bool). x T F F`) THEN
   REWRITE_TAC [vat_first_after; vat_idle; vat_swap; vat_grow; vat_arrival]);;
