"""Exact obligations for two finite fibers seen through different resident readers.

Each input occurrence supplies its alternative and the result of the reader at
that ordinal. Candle checks the transfer law for all readers with those finite
graphs and all predicates on their common output. The vat replays each actual
reader at its own cut to supply the graph. Repeated inputs can yield different
readings, and the two fibers need not share any underlying alternatives.
"""
import hashlib

from . import common


PROFILE = "observed-fiber-v1"


def _validate(scope, old, new):
    if not all(isinstance(rows, list) and len(rows) <= common.MAX_OPTIONS for rows in (old, new)):
        raise ValueError("expected two bounded lists of observed occurrences")
    if not all(isinstance(row, list) and len(row) == 2 and all(common._nat(n) for n in row)
               for rows in (old, new) for row in rows):
        raise ValueError("an observed occurrence requires a bounded natural alternative and reading")
    columns = [[row[index] for row in rows] for rows in (old, new) for index in (0, 1)]
    common.validate_claim(scope, [[i, col] for i, col in enumerate(columns)])


def difference(rows, known):
    prior = {reading for _, reading in known}
    return list(dict.fromkeys(reading for _, reading in rows if reading not in prior))


_TERMS = r"""
let of_and xs = if xs = [] then `T` else list_mk_conj xs;;
let of_or xs = if xs = [] then `F` else list_mk_disj xs;;
let of_join xs = if xs = [] then TRUTH else end_itlist CONJ xs;;
let of_word bits =
  let k = mk_var("view_bits",itlist (fun b ty -> mk_fun_ty bool_ty ty) bits bool_ty) in
  mk_abs(k,list_mk_comb(k,bits));;
let of_members x xs =
  of_or (map (fun y -> of_and (map2 (curry mk_eq) x y)) xs);;
let of_exact froms dest extra =
  of_and (map (fun x -> of_members x (froms @ extra)) dest @
          map (fun x -> of_members x dest) extra @
          map (fun x -> mk_neg(of_members x froms)) extra);;
let of_facts terms th =
  if terms = [] then [] else CONJUNCTS th;;
let of_subset p froms dest extra =
  let old = map (fun th -> mk_comb(p, lhand (concl th))) froms
  and next = map (fun th -> mk_comb(p, lhand (concl th))) dest
  and added = map (fun t -> mk_comb(p,t)) extra in
  let cover xs available =
    of_join (map (fun goal -> find (fun th -> aconv (concl th) goal) available) xs) in
  let normalized proofs terms =
    map2 (fun eq th -> EQ_MP (AP_TERM p eq) th) proofs
         (of_facts terms (ASSUME(of_and terms))) in
  let old_facts = normalized froms old and new_facts = normalized dest next in
  let forward = DISCH (of_and next) (cover added new_facts) in
  let held = old_facts @ of_facts added (ASSUME(of_and added)) in
  let restore eq =
    let peq = AP_TERM p eq in
    EQ_MP (SYM peq) (find (fun th -> aconv (concl th) (rand(concl peq))) held) in
  let backward = DISCH (of_and added) (of_join (map restore dest)) in
  DISCH (of_and old) (IMP_ANTISYM_RULE forward backward);;
(* Map an actual finite existential witness to an occurrence with the same
   reading. The empty disjunction is False. No choice or double negation. *)
let of_any terms goals send =
  let rec walk xs th =
    if xs = [] then CONTR (of_or goals) th else
    if tl xs = [] then send th else
    let a,b = dest_disj(concl th) in
    DISJ_CASES th (send (ASSUME a)) (walk (tl xs) (ASSUME b)) in
  DISCH (of_or terms) (walk terms (ASSUME(of_or terms)));;
let of_position key xs =
  let rec search i ys =
    if aconv key (hd ys) then i else search (i+1) (tl ys) in search 0 xs;;
let of_exists p equations classes =
  let eqs = map (AP_TERM p) equations in
  let reached = map (lhand o concl) eqs and values = map (rand o concl) eqs in
  let seen = map (fun y -> mk_comb(p,y)) classes in
  let send th =
    let v = EQ_MP (el (of_position (concl th) reached) eqs) th in
    wit_intro (of_position (concl v) seen) seen v in
  let restore th =
    let i = of_position (concl th) values in
    wit_intro i reached (EQ_MP (SYM(el i eqs)) th) in
  IMP_ANTISYM_RULE (of_any reached seen send) (of_any seen reached restore);;
let of_instance idxshape argshape outshape oldrows newrows shared added lost =
  let wty bits = type_of(of_word bits) in
  let readty = mk_fun_ty (wty idxshape) (mk_fun_ty (wty argshape) (wty outshape)) in
  let left = mk_var("read_before",readty) and right = mk_var("read_after",readty) in
  let p = mk_var("property",mk_fun_ty (wty outshape) bool_ty) in
  let equations r = map (fun (i,x,y) -> mk_eq(list_mk_comb(r,[of_word i;of_word x]),of_word y)) in
  let before = equations left oldrows and after = equations right newrows in
  let premise = of_and (before @ after) in
  let facts = of_facts (before @ after) (ASSUME premise) in
  let witnesses eqs = map (fun eq -> find (fun th -> aconv (concl th) eq) facts) eqs in
  let old = witnesses before and now = witnesses after in
  let laws = of_join [of_subset p old now (map of_word added);
                      of_subset p now old (map of_word lost);
                      of_exists p now (map of_word (shared @ added));
                      of_exists p old (map of_word (shared @ lost))] in
  let values = map (fun (i,x,y) -> y) in
  let exact = mk_conj(of_exact (values oldrows) (values newrows) added,
                      of_exact (values newrows) (values oldrows) lost) in
  CONJ (prove(exact,REWRITE_TAC [])) (GENL [left;right;p] (DISCH premise laws));;
"""


def _bits(n, size):
    return common._list("`T`" if bit == "1" else "`F`" for bit in format(n, f"0{size}b"))


def _check_size(nold, nnew, na, nl, out_width):
    comparisons = nnew * (nold + na) + na * (nnew + nold) + nold * (nnew + nl) + nl * (nold + nnew)
    if comparisons * out_width > common.MAX_TERM_BITS:
        raise ValueError("observed difference exceeds the finite comparison budget")


def _run_scoped(scope, terms, instance):
    pin = common._list(common._word(n) for n in scope)
    return common._run_events(common._TERMS + terms +
                              f"let () = Kernel.print_thm (wit_close (wit_encode_scope {pin}) ({instance}));;\n", 1)[0]


def _event(scope, old, new, added, lost):
    _validate(scope, old, new)
    if added != difference(new, old) or lost != difference(old, new):
        raise ValueError("residual readings disagree with the reached reader images")
    idx_width = max(1, (max(len(old), len(new)) - 1).bit_length())
    def width(col):
        return max([1] + [row[col].bit_length() for row in old + new])
    arg_width, out_width = width(0), width(1)
    # Expanded finite membership equalities and occurrence equations form
    # part of the exported proposition. Bound them before calling the kernel.
    _check_size(len(old), len(new), len(added), len(lost), out_width)

    def graph(rows):
        return common._list(f"({_bits(i, idx_width)},{_bits(x, arg_width)},{_bits(y, out_width)})"
                            for i, (x, y) in enumerate(rows))

    def readings(values):
        return common._list(_bits(v, out_width) for v in values)
    shapes = " ".join(_bits(0, size) for size in (idx_width, arg_width, out_width))
    old_values = {y for _, y in old}
    shared = list(dict.fromkeys(y for _, y in new if y in old_values))
    instance = (f"of_instance {shapes} {graph(old)} {graph(new)} "
                f"{readings(shared)} {readings(added)} {readings(lost)}")
    return _run_scoped(scope, _TERMS, instance)


def prove(scope, old_pairs, new_pairs):
    _validate(scope, old_pairs, new_pairs)
    added, lost = difference(new_pairs, old_pairs), difference(old_pairs, new_pairs)
    event = _event(scope, old_pairs, new_pairs, added, lost)
    return {"profile": PROFILE, "added": added, "lost": lost, "event_sha256": hashlib.sha256(event).hexdigest()}


def verify(scope, old_pairs, new_pairs, certificate):
    if (not isinstance(certificate, dict) or set(certificate) != {"profile", "added", "lost", "event_sha256"}
            or certificate["profile"] != PROFILE
            or any(not isinstance(xs, list) or not all(common._nat(x) for x in xs)
                   for xs in (certificate["added"], certificate["lost"]))):
        raise ValueError("expected an observed fiber certificate")
    event = _event(scope, old_pairs, new_pairs, certificate["added"], certificate["lost"])
    digest = hashlib.sha256(event).hexdigest()
    if certificate["event_sha256"] != digest:
        raise ValueError("observed fiber certificate names another cut, graph, or residual")
    return digest
