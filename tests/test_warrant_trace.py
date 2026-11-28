"""A contracted Candle proof and its uncontracted history of funded case rows."""
from copy import deepcopy
import unittest

from candle import common, rowmap, transport
from runtime import scoped_ground, scoped_ground_candle as planner, scoped_ground_origins as origins
from runtime.capsule_store import digest
from runtime.scoped_warrant_trace import TraceGap, receipt_id, trace_case, trace_words


FACT = [4, 8, 88]
DONOR = {"world": 17, "root": 21}


def edition(image, cases, maps=()):
    # Each parked edition captures this occurrence and its own rule table.
    revision = len(image["turns"]) + 1
    image["turns"].append({"status": "family-wait", "event": {
        "invocation": [1, 2], "row": [8, 88], "journal": [], "claims": [[label, *FACT] for label, _ in cases]}})
    rule = dict(ground=FACT[:2], provider=DONOR, cases=cases)
    if maps:
        rule["row_maps"] = list(maps)
    ticket = dict(format="scoped-ticket/1", world=11, branch=3, revision=revision, epoch=revision + 7,
                  origin=None, authority=digest(rule), image=digest(image))
    scope = [54, 1, 11, 3, ticket["epoch"], 17, 21, *FACT,
             *scoped_ground._digest_words([None, [], image]), *scoped_ground._digest_words(rule)]
    return dict(source=dict(world=11, branch=3, root=99), ticket=ticket, fact=FACT, rule=rule,
                donor=DONOR, claim=dict(scope=scope, cases=cases))


def projection(sources, target, *, residual_pick=None, contract=False):
    claim = target["claim"]
    question = dict(DONOR, caller=11, branch=3, candidate=88, claim=claim)
    maps = target["rule"]["row_maps"]
    sources, edges = planner.projection_edges(question, sources, maps)
    graphs = [transport._source_nodes(source["claim"], 88, source["proof"]) for source in sources]
    derivation = {"sources": [receipt_id(source) for source in sources], "residual": None}
    if residual_pick is not None:
        row = edges.index(None)
        statement = dict(scope=planner.delta_scope(question, sources, maps), cases=[claim["cases"][row]])
        leaf = dict(profile=common.PROFILE, picks=[residual_pick], event_sha256="d" * 64)
        derivation["residual"] = receipt_id(dict(claim=statement, proof=leaf))
        graphs.append(transport._source_nodes(statement, 88, leaf))
        edges[row] = [len(sources), 0, list(range(len(claim["cases"][row][1])))]
    nodes = transport.projection_nodes(claim, graphs, edges, contract=contract)
    event = digest(claim)
    nodes[-1]["event_sha256"] = event
    target.update(proof=dict(profile=rowmap.PROFILE, nodes=nodes, event_sha256=event), derivation=derivation)


def archive(contract):
    image = {"turns": []}
    a = edition(image, [[41, [88, 7, 88]]])
    a["proof"] = dict(profile=common.PROFILE, picks=[2], event_sha256="a" * 64)
    b = edition(image, [*a["claim"]["cases"], [53, [88, 88, 7]], [61, [1, 88, 88]]],
                [dict(origin=a["proof"]["event_sha256"], source=41, target=53, positions=[0, 2, 1])])
    projection([a], b, residual_pick=2)
    c = edition(image, [*b["claim"]["cases"], [64, [7, 88, 88]]],
                [dict(origin=b["proof"]["event_sha256"], source=53, target=64, positions=[2, 1, 0])])
    projection([a, b], c, contract=contract)
    saved = dict(world=11, branch=3, root=99, parent=None, revision=3, image=image, ground_origins=[a, b, c])
    for record in saved["ground_origins"]:
        record["route"] = [origins._hop(saved)]
    origins.validate(saved)
    return saved["ground_origins"]


class WarrantHistory(unittest.TestCase):
    def test_contraction_keeps_actual_intermediate_authority_and_alternative(self):
        for contracted in (False, True):
            with self.subTest(contracted=contracted):
                a, b, c = archive(contracted)
                if contracted:
                    self.assertNotIn(b["claim"], [n["claim"] for n in c["proof"]["nodes"]])
                trace = trace_case([c, a, b], receipt_id(c), 64)
                self.assertEqual(trace_words(trace), ((11, 3, 1, 8, 41, 2), (11, 3, 2, 9, 53, 1),
                                                     (11, 3, 3, 10, 64, 1)))
                residual = trace_case([a, b, c], receipt_id(c), 61)
                self.assertEqual(trace_words(residual), ((11, 3, 2, 9, 61, 2), (11, 3, 3, 10, 61, 2)))
                direct = trace_case([a, b, c], receipt_id(c), 41)
                self.assertEqual(trace_words(direct), ((11, 3, 1, 8, 41, 2), (11, 3, 3, 10, 41, 2)))

    def test_missing_or_legacy_receipt_cannot_be_reconstructed_from_candle_nodes(self):
        a, b, c = archive(True)
        self.assertEqual(trace_case([a, c], receipt_id(c), 64), TraceGap(receipt_id(b), 64, "missing-origin"))
        legacy = deepcopy(b)
        del legacy["derivation"]
        self.assertEqual(trace_case([a, legacy, c], receipt_id(c), 64),
                         TraceGap(receipt_id(b), 53, "missing-derivation"))

    def test_an_equal_value_in_another_slot_does_not_authorize_changing_the_map(self):
        a, b, c = archive(False)
        altered = deepcopy(c)
        altered["rule"]["row_maps"][0]["positions"] = [1, 2, 0]
        # A changed historical map would otherwise select 88 in slot 2.
        # Check derivation replays all selected occurrence maps at import.
        image = {"turns": [{"status": "family-wait", "event": {"claims": [[41, *FACT]], "row": [8, 88],
                                                                 "invocation": [1, 2], "journal": []}}] * 3}
        with self.assertRaisesRegex(ValueError, "historically authorized row maps"):
            origins._check_derivation(altered, {receipt_id(a): a, receipt_id(b): b}, image)
