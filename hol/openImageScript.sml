Theory openImage
Ancestors
  requestTransport alist list option pair arithmetic

(* A portable image consists of a finite control table and a journal of
   addressed, proof-relevant answers. Program counters index the table.
   Cycles remain finite data; fuel bounds only newly consumed answers. *)
Datatype:
  oi_ins = OIStop num num num
         | OIAsk num ((num # num) list) num
         | OIPut num num num num
End

Datatype:
  oi_out = OIBad | OIEdit num | OIStale num | OIParked num num | OIYield num
         | OIValue num num | OIWrote num num num | OIDenied num num
End

Datatype:
  oi_loaded = OILoaded num num | OIChanged num | OIRevoked num
End

Datatype:
  oi_turn = OIAt oi_out | OIMove num num num bool
End

Definition oi_fetch_def:
  oi_fetch [] i = NONE /\
  oi_fetch (x::xs) 0 = SOME x /\
  oi_fetch (x::xs) (SUC i) = oi_fetch xs i
End

Definition oi_next_def:
  oi_next cases fallback r =
    case ALOOKUP cases r of NONE => fallback | SOME i => i
End

Definition oi_advance_def:
  oi_advance code pc q a =
    case oi_fetch code pc of
    | SOME (OIAsk key cases fallback) =>
        if key = q then SOME (oi_next cases fallback a) else NONE
    | _ => NONE
End

Definition oi_clock_def:
  oi_clock (t:(num # num # bool) list) = rq_clock_code (MAP (λ(q,a,b). b) t)
End

Definition oi_last_def:
  oi_last (t:(num # num # bool) list) =
    FOLDL (λprevious (q,a,b). a) 0 t
End

Definition oi_eval_def:
  oi_eval bias gain clockGain t = bias + gain * oi_last t + clockGain * oi_clock t
End

Definition oi_node_ok_def:
  oi_node_ok n (OIStop bias gain c) = T /\
  oi_node_ok n (OIPut g bias gain c) = T /\
  oi_node_ok n (OIAsk key cases fallback) =
    (fallback < n /\ ALL_DISTINCT (MAP FST cases) /\ EVERY (λ(r,p). p < n) cases)
End

Definition oi_image_ok_def:
  oi_image_ok code entry <=> entry < LENGTH code /\ EVERY (oi_node_ok (LENGTH code)) code
End

Definition oi_pc_def:
  oi_pc code pc [] = SOME pc /\
  oi_pc code pc ((q,a,b)::t) =
    case oi_advance code pc q a of NONE => NONE | SOME p => oi_pc code p t
End

(* At an archived read, both versions must still ask that question. On
   accepting its answer they can transfer to different program counters.
   The current cut supplies the entire old reply, including its clock bit. *)
Definition oi_load_def:
  oi_load old new facts p p' n [] = (OILoaded p p',[]) /\
  oi_load old new facts p p' n ((q,a,b)::t) =
    case (oi_advance old p q a, oi_advance new p' q a) of
      (SOME u,SOME v) =>
        if ALOOKUP facts q = SOME (a,b) then
          let (result,kept) = oi_load old new facts u v (SUC n) t
          in (result,(q,a,b)::kept)
        else (OIRevoked n,[])
    | _ => (OIChanged n,[])
End

Definition oi_step_def:
  oi_step code facts grants pc tape =
    case oi_fetch code pc of
      NONE => OIAt OIBad
    | SOME (OIStop bias gain c) => OIAt (OIValue pc (oi_eval bias gain c tape))
    | SOME (OIPut g bias gain c) =>
        if MEM g grants then OIAt (OIWrote pc g (oi_eval bias gain c tape))
        else OIAt (OIDenied pc g)
    | SOME (OIAsk q cases fallback) =>
        case ALOOKUP facts q of
          NONE => OIAt (OIParked pc q)
        | SOME (a,b) => OIMove (oi_next cases fallback a) q a b
End

Definition oi_drive_def:
  oi_drive code facts grants 0 pc tape =
    (case oi_step code facts grants pc tape of
      OIAt out => (out,tape) | OIMove u q a b => (OIYield pc,tape)) /\
  oi_drive code facts grants (SUC n) pc tape =
    (case oi_step code facts grants pc tape of
      OIAt out => (out,tape)
    | OIMove u q a b => oi_drive code facts grants n u (tape ++ [(q,a,b)]))
End

Definition oi_run_def:
  oi_run old new entry tape facts grants fuel =
    if oi_image_ok old entry /\ oi_image_ok new entry /\ ALL_DISTINCT (MAP FST facts) then
      let (accepted,kept) = oi_load old new facts entry entry 0 tape in
      case accepted of
        OILoaded p p' => oi_drive new facts grants fuel p' kept
      | OIChanged n => (OIEdit n,kept)
      | OIRevoked n => (OIStale n,kept)
    else (OIBad,[])
End

Theorem oi_fetch_defined:
  !code pc. IS_SOME (oi_fetch code pc) <=> pc < LENGTH code
Proof
  Induct >> simp[oi_fetch_def] >> Cases_on `pc` >> simp[oi_fetch_def]
QED

Theorem oi_fetch_member:
  !code pc x. oi_fetch code pc = SOME x ==> MEM x code
Proof
  Induct >> simp[oi_fetch_def] >> Cases_on `pc` >> simp[oi_fetch_def] >> metis_tac[]
QED

Theorem oi_next_bound:
  oi_node_ok n (OIAsk q cases fallback) ==> oi_next cases fallback r < n
Proof
  simp[oi_node_ok_def,oi_next_def,EVERY_MEM,FORALL_PROD] >> strip_tac >>
  Cases_on `ALOOKUP cases r` >> simp[] >> metis_tac[ALOOKUP_MEM]
QED

Theorem oi_advance_bound:
  oi_image_ok code entry /\ oi_advance code pc q a = SOME u ==> u < LENGTH code
Proof
  simp[oi_image_ok_def,EVERY_MEM,oi_advance_def] >> strip_tac >>
  Cases_on `oi_fetch code pc` >> gvs[] >> Cases_on `x` >> gvs[] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[oi_fetch_member,oi_next_bound]
QED
