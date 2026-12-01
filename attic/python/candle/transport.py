"""Transport a checked common-witness derivation along a resident's row map.

A leaf replays the provider's original membership steps. An internal node
specializes each source theorem's universally quantified acceptance predicate
to ignore the source clock and take its context from the destination. Thus its
membership and conditional acceptance proofs can be projected together. The
result still requires the destination's own acceptance premises.

The owner selects eligible historical receipts and checks addressed delta
replies. This module checks the mathematical claims offered by those receipts.
"""
import hashlib
import json
import re

from . import common, rowmap

PROFILE = "common-transport-v1"
MAX_NODES = common.MAX_CASES + 1
MAX_GRAPH_CASES = MAX_NODES * common.MAX_CASES
# Keep ordinary histories visible. Periodically compose the row projections
# all the way to the provider's original leaf, so regrading can continue.
HISTORY_NODES = 12
HISTORY_ROWS = 192

_TRANSPORT = r"""
let transport_pull source =
  let ignored = mk_var("old_view",wit_type) in
  let pred = mk_abs(ignored,mk_comb(wit_pred,wit_ctx)) in
  BETA_RULE (SPECL [wit_null;wit_zero;wit_one;wit_nil;wit_cons;pred] source);;
let rec transport_project i count th =
  if count = 1 then th
  else if i = 0 then CONJUNCT1 th
  else transport_project (i-1) (count-1) (CONJUNCT2 th);;
let transport_row value (idbits,words,proved) =
  let id = wit_nat idbits and values = map wit_nat words in
  let equalities = map (fun a -> mk_eq(value,a)) values in
  let accepts v = list_mk_comb(wit_pred,[wit_ctx;id;v]) in
  let rule = mk_imp(list_mk_conj (map accepts values),accepts value) in
  prove(mk_conj(list_mk_disj equalities,rule),ACCEPT_TAC proved);;
"""


def _digest(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def _claim(value):
    if not isinstance(value, dict) or set(value) != {"scope", "cases"}:
        raise ValueError("expected a Candle scope and case table")
    common.validate_claim(value["scope"], value["cases"])
    if not value["cases"]:
        raise ValueError("cannot bind a common witness from an empty observation")
    return value


def _graph(nodes, witness, *, producing=False, allow_row_maps=True):
    """Generate only kernel programs from this bounded data-only proof language."""
    if not common._nat(witness):
        raise ValueError("transport needs a natural candidate")
    if not isinstance(nodes, list) or not 0 < len(nodes) <= MAX_NODES:
        raise ValueError("transport exceeds the finite proof graph bound")
    script = [common._TERMS, _TRANSPORT, rowmap.TERMS] if allow_row_maps else [common._TERMS, _TRANSPORT]
    rows = 0
    needed = set()
    for i, node in enumerate(nodes):
        if not isinstance(node, dict) or set(node) not in (
                {"claim", "picks", "event_sha256"}, {"claim", "from", "event_sha256"}):
            raise ValueError("malformed transport proof node")
        is_goal = i == len(nodes) - 1
        if not (producing and is_goal) and not _digest(node["event_sha256"]):
            raise ValueError("malformed transport theorem digest")
        claim = _claim(node["claim"])
        scope, cases = claim["scope"], claim["cases"]
        rows += len(cases)
        if rows > MAX_GRAPH_CASES:
            raise ValueError("transport exceeds the finite proof row bound")
        if "picks" in node:
            if is_goal:
                raise ValueError("transport needs a derived conclusion")
            term = common._leaf_term(scope, cases, witness, node["picks"])
        else:
            edges = node["from"]
            if not isinstance(edges, list) or len(edges) != len(cases):
                raise ValueError("expected one source projection per target case")
            terms = []
            for (event, options), edge in zip(cases, edges):
                if (not isinstance(edge, list) or len(edge) not in (2, 3)
                        or not all(common._nat(n) for n in edge[:2])):
                    raise ValueError("malformed transport projection")
                source, row = edge[:2]
                if source >= i:
                    raise ValueError("transport projection must reference a prior theorem")
                source_rows = nodes[source]["claim"]["cases"]
                if row >= len(source_rows):
                    raise ValueError("source case lies outside the cited theorem")
                needed.add(source)
                words = common._list(common._word(n) for n in options)
                if len(edge) == 3:
                    if not allow_row_maps:
                        raise ValueError("explicit case map requires the row-map profile")
                    slots = rowmap.positions(source_rows[row][1], options, edge[2])
                    if not slots:
                        raise ValueError("cannot transport membership from an empty source row")
                    indices = common._list(str(n) for n in slots)
                    projection = (f"reindex_row (wit_nat {common._word(witness)}) {common._word(event)} "
                                  f"{words} {indices} transport_node_{source} {row} {len(source_rows)}")
                else:
                    if source_rows[row] != [event, options]:
                        raise ValueError("projected case disagrees with the destination")
                    projection = f"transport_project {row} {len(source_rows)} transport_rows_{source}"
                terms.append(f"({common._word(event)},{words},{projection})")
            scope_term = common._list(common._word(n) for n in scope)
            term = (f"wit_close (wit_encode_scope {scope_term}) (end_itlist CONJ "
                    f"(map (transport_row (wit_nat {common._word(witness)})) {common._list(terms)}))")
        script.append(f"let transport_node_{i} = {term};;")
        script.append(f"let () = Kernel.print_thm transport_node_{i};;")
        if not is_goal:
            script.append(f"let transport_rows_{i} = transport_pull transport_node_{i};;")
    if needed != set(range(len(nodes) - 1)):
        raise ValueError("transport proof contains an unused source theorem")
    return "\n".join(script) + "\n"


def _check(nodes, witness, *, producing=False, allow_row_maps=True):
    program = _graph(nodes, witness, producing=producing, allow_row_maps=allow_row_maps)
    events = common._run_events(program, len(nodes))
    for i, (node, event) in enumerate(zip(nodes, events)):
        if producing and i == len(nodes) - 1:
            break
        if hashlib.sha256(event).hexdigest() != node["event_sha256"]:
            raise ValueError("transport source or target names another sequent or scope")
    return events[-1]


def _certificate_nodes(claim, proof):
    if (not isinstance(proof, dict) or set(proof) != {"profile", "nodes", "event_sha256"}
            or proof["profile"] not in (PROFILE, rowmap.PROFILE) or not _digest(proof["event_sha256"])):
        raise ValueError("malformed transported Candle certificate")
    nodes = proof["nodes"]
    if (not isinstance(nodes, list) or not 0 < len(nodes) <= MAX_NODES
            or not isinstance(nodes[-1], dict) or nodes[-1].get("claim") != claim
            or nodes[-1].get("event_sha256") != proof["event_sha256"]):
        raise ValueError("transport certificate does not match the requested conclusion")
    return nodes


def _source_nodes(claim, witness, proof):
    if isinstance(proof, dict) and proof.get("profile") in (PROFILE, rowmap.PROFILE):
        nodes = _certificate_nodes(claim, proof)
        # Validate local indexes before embedding the graph in a larger one.
        _graph(nodes, witness, allow_row_maps=proof["profile"] == rowmap.PROFILE)
        return nodes
    if (not isinstance(proof, dict) or set(proof) != {"profile", "picks", "event_sha256"}
            or proof["profile"] != common.PROFILE or not _digest(proof["event_sha256"])):
        raise ValueError("malformed source membership certificate")
    return [{"claim": claim, "picks": proof["picks"], "event_sha256": proof["event_sha256"]}]


def _attach_graphs(graphs):
    nodes, ends, shared = [], [], {}
    for incoming in graphs:
        indices = []
        for prior in incoming:
            node = dict(prior)
            if "from" in node:
                node["from"] = [[indices[edge[0]], *edge[1:]] for edge in node["from"]]
            # A matching conclusion alone cannot identify its derivation.
            key = json.dumps(node, sort_keys=True, separators=(",", ":"))
            if key not in shared:
                shared[key] = len(nodes)
                nodes.append(node)
            indices.append(shared[key])
        ends.append(indices[-1])
    return nodes, ends


def _original_leaf(graph, row, slots):
    node = graph[-1]
    while "from" in node:
        edge = node["from"][row]
        slots = rowmap.then(edge[2] if len(edge) == 3 else None, slots)
        parent, row = edge[:2]
        node = graph[parent]
    return node, row, slots


def _select_rows(target, sources, source_for_case, row_maps):
    if row_maps is not None:
        if source_for_case is not None or not isinstance(row_maps, list) or len(row_maps) != len(target):
            raise ValueError("provide one explicit map per target row")
        selected = []
        for destination, edge in zip(target, row_maps):
            if (not isinstance(edge, list) or len(edge) != 3 or not all(common._nat(n) for n in edge[:2])
                    or edge[0] >= len(sources)):
                raise ValueError("malformed source row map")
            i, row, slots = edge
            prior = sources[i]["claim"]["cases"]
            if row >= len(prior):
                raise ValueError("source row outside its case table")
            selected.append((i, row, rowmap.positions(prior[row][1], destination[1], slots)))
    else:
        if source_for_case is None:
            source_for_case = [
                next((i for i, s in enumerate(sources) if row in s["claim"]["cases"]), None)
                for row in target]
        if (not isinstance(source_for_case, list) or len(source_for_case) != len(target)
                or not all(common._nat(i) and i < len(sources) for i in source_for_case)):
            raise ValueError("missing source theorem for a target case")
        selected = []
        for row, i in zip(target, source_for_case):
            table = sources[i]["claim"]["cases"]
            if row not in table:
                raise ValueError("selected source does not prove the destination case")
            selected.append((i, table.index(row), None))
    return selected


def projection_nodes(claim, graphs, selected, *, contract=False):
    """Assemble already validated source graphs and (source, row, slots) selections.

    This pure operation reconstructs provenance. Checking the claims, source
    receipts and final theorem belongs to the receiving caller.
    """
    if contract:
        leaves = [_original_leaf(graphs[i], row, slots) for i, row, slots in selected]
        nodes, ends = _attach_graphs([[leaf] for leaf, _, _ in leaves])
        selected = [(end, row, slots) for end, (_, row, slots) in zip(ends, leaves)]
    else:
        nodes, ends = _attach_graphs(graphs)
        selected = [(ends[i], row, slots) for i, row, slots in selected]
    projections = [[i, row] if slots is None else [i, row, slots] for i, row, slots in selected]
    nodes.append({"claim": claim, "from": projections, "event_sha256": None})
    return nodes


def compose(claim, witness, sources, *, source_for_case=None, row_maps=None):
    """Derive the receiving theorem from archived rows for the same witness.

    By default each destination row is projected verbatim. Alternatively,
    row_maps gives [source, row, positions] for each destination row. Each
    source alternative must be preserved at its designated destination slot.
    """
    _claim(claim)
    if not isinstance(sources, list) or not 0 < len(sources) < MAX_NODES:
        raise ValueError("expected a bounded nonempty list of source receipts")
    for source in sources:
        if not isinstance(source, dict) or set(source) != {"claim", "proof"}:
            raise ValueError("expected a source claim and its proof")
        _claim(source["claim"])
    target = claim["cases"]
    selected = _select_rows(target, sources, source_for_case, row_maps)
    if {i for i, _, _ in selected} != set(range(len(sources))):
        raise ValueError("unused transport source")
    graphs = [_source_nodes(s["claim"], witness, s["proof"]) for s in sources]
    large = (1 + sum(map(len, graphs)) > HISTORY_NODES or
             len(target) + sum(len(n["claim"]["cases"]) for g in graphs for n in g) > HISTORY_ROWS)
    contract = large and any(len(g) > 1 for g in graphs)
    if contract:
        # Authenticate any intermediate that will disappear from the portable
        # derivation. Its original event is still held in the owner's journal.
        verified = set()
        for graph in graphs:
            if len(graph) > 1:
                identity = json.dumps(graph, sort_keys=True, separators=(",", ":"))
                if identity not in verified:
                    _check(graph, witness)
                    verified.add(identity)
    nodes = projection_nodes(claim, graphs, selected, contract=contract)
    mapped = any(len(edge) == 3 for node in nodes for edge in node.get("from", []))
    event = _check(nodes, witness, producing=True, allow_row_maps=mapped)
    digest = hashlib.sha256(event).hexdigest()
    nodes[-1]["event_sha256"] = digest
    return {"profile": rowmap.PROFILE if mapped else PROFILE, "nodes": nodes, "event_sha256": digest}


def replay(claim, witness, proof):
    """Recheck all archived leaves and every transport step in one fresh kernel."""
    nodes = _certificate_nodes(_claim(claim), proof)
    return _check(nodes, witness, allow_row_maps=proof["profile"] == rowmap.PROFILE)
