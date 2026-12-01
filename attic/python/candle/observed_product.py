"""A finite Candle proof for a product of independently interpreted resident readers.

Each axis has its own input functions and bounded word type. The proof builds
the product pointwise on an actual occurrence, using its ordinal and candidate
for every axis. It quantifies over predicates on those tuples.
"""
import hashlib

from . import common, observed_fiber as fiber


PROFILE = "observed-product-v1"
MAX_ARITY = common.MAX_CASES


_TERMS = r"""
let oj_instance idxshape argshape shapes oldrows newrows shared added lost =
  let wty bits = type_of(of_word bits) in
  let types = map wty shapes in
  let k = mk_var("observe_tuple",itlist mk_fun_ty types bool_ty) in
  let literal xs = mk_abs(k,list_mk_comb(k,map of_word xs)) in
  let p = mk_var("joint_property",mk_fun_ty (type_of(literal shapes)) bool_ty) in
  let make prefix =
    let rec readers i ts = if ts = [] then [] else
      mk_var(prefix ^ string_of_int i,mk_fun_ty (wty idxshape) (mk_fun_ty (wty argshape) (hd ts)))
      ::readers (i+1) (tl ts) in readers 0 types in
  let equations rs (i,x,ys) =
    map2 (fun r y -> mk_eq(list_mk_comb(r,[of_word i;of_word x]),of_word y)) rs ys in
  let left = make "before" and right = make "after" in
  let before = map (equations left) oldrows and after = map (equations right) newrows in
  let eqs = flat(before @ after) in
  let premise = of_and eqs in
  let facts = of_facts eqs (ASSUME premise) in
  let rec apply head eqs =
    if eqs = [] then head else
    let fact = find (fun th -> aconv (concl th) (hd eqs)) facts in
    apply (MK_COMB(head,fact)) (tl eqs) in
  let tuple es = ABS k (apply (REFL k) es) in
  let old = map tuple before and now = map tuple after in
  let laws = of_join [of_subset p old now (map literal added);
                      of_subset p now old (map literal lost);
                      of_exists p now (map literal (shared @ added));
                      of_exists p old (map literal (shared @ lost))] in
  let values = map (fun (i,x,ys) -> flat ys) in
  let exact = mk_conj(of_exact (values oldrows) (values newrows) (map flat added),
                      of_exact (values newrows) (values oldrows) (map flat lost)) in
  CONJ (prove(exact,REWRITE_TAC [])) (GENL (left @ right @ [p]) (DISCH premise laws));;
"""


def _vector(arity, xs):
    return isinstance(xs, list) and len(xs) == arity and all(common._nat(x) for x in xs)


def _classes(scope, arity, old, new):
    if not common._nat(arity) or not 1 <= arity <= MAX_ARITY:
        raise ValueError("expected a bounded positive number of reader axes")
    for rows in (old, new):
        if not isinstance(rows, list) or len(rows) > common.MAX_OPTIONS:
            raise ValueError("expected a finite occurrence graph")
        if any(not isinstance(row, list) or len(row) != 2 or not _vector(arity, row[1]) for row in rows):
            raise ValueError("each occurrence must report one bounded word for every reader")
    common.validate_claim(scope, [[0, [x for x, _ in old]], [1, [x for x, _ in new]]])
    if sum(max(1, n.bit_length()) for _, v in old + new for n in v) > common.MAX_TERM_BITS:
        raise ValueError("joint observation graph exceeds the finite proof budget")
    a, b = (dict.fromkeys(tuple(v) for _, v in rows) for rows in (old, new))
    shared = [list(v) for v in b if v in a]
    added = [list(v) for v in b if v not in a]
    lost = [list(v) for v in a if v not in b]
    return shared, added, lost


def _event(scope, arity, old, new, classes):
    shared, added, lost = classes
    rows = old + new
    widths = [max([1] + [v[j].bit_length() for _, v in rows]) for j in range(arity)]
    arg_width = max([1] + [x.bit_length() for x, _ in rows])
    idx_width = max(1, (max(len(old), len(new)) - 1).bit_length())
    fiber._check_size(len(old), len(new), len(added), len(lost), sum(widths))
    bits = fiber._bits

    def vector(xs):
        return common._list(bits(x, width) for x, width in zip(xs, widths))

    def graph(pairs):
        return common._list(f"({bits(i, idx_width)},{bits(x, arg_width)},{vector(y)})"
                            for i, (x, y) in enumerate(pairs))

    groups = " ".join(common._list(vector(v) for v in group) for group in (shared, added, lost))
    instance = (f"oj_instance {bits(0, idx_width)} {bits(0, arg_width)} {vector([0] * arity)} "
                f"{graph(old)} {graph(new)} {groups}")
    return fiber._run_scoped(scope, fiber._TERMS + _TERMS, instance)


def prove(scope, arity, old_pairs, new_pairs):
    classes = _classes(scope, arity, old_pairs, new_pairs)
    event = _event(scope, arity, old_pairs, new_pairs, classes)
    return {"profile": PROFILE, "arity": arity, "added": classes[1], "lost": classes[2],
            "event_sha256": hashlib.sha256(event).hexdigest()}


def verify(scope, arity, old_pairs, new_pairs, certificate):
    classes = _classes(scope, arity, old_pairs, new_pairs)
    if (not isinstance(certificate, dict) or set(certificate) != {"profile", "arity", "added", "lost", "event_sha256"}
            or certificate["profile"] != PROFILE or not common._nat(certificate["arity"])
            or certificate["arity"] != arity):
        raise ValueError("expected a joint observation certificate with this arity")
    for key, expected in zip(("added", "lost"), classes[1:]):
        xs = certificate[key]
        if not isinstance(xs, list) or any(not _vector(arity, v) for v in xs) or xs != expected:
            raise ValueError("claimed change of joint readings disagrees with these occurrences")
    event = _event(scope, arity, old_pairs, new_pairs, classes)
    digest = hashlib.sha256(event).hexdigest()
    if certificate["event_sha256"] != digest:
        raise ValueError("joint observer certificate names another scope or occurrence graph")
    return digest
