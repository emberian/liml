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


class WarrantBook(unittest.TestCase):
    def setUp(self):
        from runtime.resident import Store
        from runtime import scoped_warrant_book, scoped_lineage
        from runtime.capsule_store import packed
        self.book = scoped_warrant_book
        self.home = Store(':memory:', 11, None)
        self.away = Store(':memory:', 19, None)
        self.addCleanup(self.home.close)
        self.addCleanup(self.away.close)
        image = {'source': {'client': {'program': [42]}}, 'turns': []}
        a = edition(image, [[41, [88, 88]]])
        a['proof'] = dict(profile=common.PROFILE, picks=[1], event_sha256='a' * 64)
        a['ticket']['authority'] = digest([{}, {}])
        self.a = a
        key = receipt_id(a)
        self.parked = dict(kind='scoped', epoch=8, origin=None, image=deepcopy(image),
                           live_policy={}, replay_policy={}, ground_payments=[FACT])
        q = dict(caller=11, branch=3, world=17, root=21, candidate=88, slot=0, claim=a['claim'])
        result = dict(status='ground-admitted', fact=FACT, claim=a['claim'], ticket=a['ticket'],
                      event_sha256=a['proof']['event_sha256'])
        reply = dict(question=q, witness=88, proof=a['proof'])
        self.home.db.execute('INSERT INTO scoped_ground_offers VALUES (?,?,?,?,?,?)',
                             ('3', 0, packed(q), packed(q), packed(reply), packed(result)))
        origins.remember_rule(self.home, '3', a['rule'])
        image['turns'].append(dict(status='answered', family_origins=[key]))
        self.parent = dict(self.parked, image=image, ground_payments=[])
        self.home.new_branch('3', self.parent)
        fork = dict(a['ticket'], revision=2, image=digest(image))
        edit = scoped_lineage.entry(fork, 4, [42], [43])
        child_image = dict(image, source={'client': {'program': [43]}})
        self.child = dict(self.parent, image=child_image, lineage=[edit])
        self.home.new_branch('4', self.child)
        self.home.event('4', op='fork-scoped-client',
                        registration=dict(parent=digest(fork), program=edit['new_program']),
                        result=dict(ticket=dict(world=11, branch=4, revision=2, image=digest(child_image),
                                                lineage=digest([edit]))))
        self.saved = dict(world=11, branch=4, root=90, parent=None, revision=2,
                          image=child_image, lineage=[edit])
        self.saved['warrant_ancestors'] = self.book.fork_ancestors(self.home, '4', self.child)

    def test_ledger_payment_and_fork_history_have_separate_custody(self):
        key = receipt_id(self.a)
        records = self.book.book(self.home, '3', self.parked)
        self.assertEqual(self.book.live_refs(records, self.home, '3', self.parked, [FACT]), [key])
        for state in (self.parent, dict(self.parked, epoch=9), dict(self.parked, ground_payments=[])):
            self.assertEqual(self.book.live_refs(records, self.home, '3', state, [FACT]), [])
        self.assertEqual(self.book.live_refs(records, self.home, '4', self.parked, [FACT]), [])
        alternate = dict(records[0], proof=dict(self.a['proof'], picks=[0]))
        with self.assertRaisesRegex(ValueError, 'ambiguous'):
            self.book.live_refs([*records, alternate], self.home, '3', self.parked, [FACT])
        child = self.book.book(self.home, '4', self.child)
        remote = self.book.archive_book(self.away, self.saved)
        self.assertEqual([receipt_id(r) for r in child], [key])
        self.assertEqual(trace_words(trace_case(remote, key, 41)), ((11, 3, 1, 8, 41, 1),))
        self.assertEqual(self.book.live_refs(remote, self.away, '4', self.parked, [FACT]), [])

    def test_foreign_fork_demands_only_the_exact_parent_receipt_closure(self):
        for mutation in ('missing', 'extra', 'wrong-parent', 'different-slot', 'sibling'):
            with self.subTest(mutation=mutation):
                saved = deepcopy(self.saved)
                bundles = saved['warrant_ancestors']
                row = bundles[0]['origins'][0]
                if mutation == 'missing':
                    bundles.clear()
                elif mutation == 'extra':
                    bundles[0]['origins'].append(row)
                elif mutation == 'wrong-parent':
                    bundles[0]['ticket'] = dict(bundles[0]['ticket'], epoch=9)
                elif mutation == 'different-slot':
                    row['proof']['picks'] = [0]
                elif mutation == 'sibling':
                    row['source']['branch'] = 5
                with self.assertRaises(ValueError):
                    self.book.archive_book(self.away, saved)

    def test_receipt_sealed_while_parked_cannot_be_used_as_an_imported_payment(self):
        first = dict(world=11, branch=3, root=81, parent=None, image=self.parked['image'], revision=1)
        forged = dict(world=19, branch=4, root=82, parent=origins._pin(first),
                      image=self.parent['image'], revision=2)
        row = dict(self.a, source=origins._pin(first), route=[origins._hop(first), origins._hop(forged)])
        forged['ground_origins'] = [row]
        from runtime.resident import Store
        fresh = Store(':memory:', 23, None)
        self.addCleanup(fresh.close)
        with self.assertRaisesRegex(ValueError, 'issuing custody'):
            self.book.archive_book(fresh, forged)

    def test_known_parent_publication_pins_private_ancestry(self):
        from runtime.capsule_store import packed
        self.away.db.execute('INSERT INTO scoped_imports VALUES (?,?,?)', ('11', '90', packed(self.saved)))
        carried = dict(self.saved, world=23, branch=5, root=91, parent=origins._pin(self.saved))
        self.assertEqual(len(self.book.archive_book(self.away, carried)), 1)
        with self.assertRaisesRegex(ValueError, 'changed a known parent history'):
            self.book.archive_book(self.away, dict(carried, warrant_ancestors=[]))
