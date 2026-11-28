"""A private section stays at its issuer while narrower views travel between vats."""

from contextlib import closing
from itertools import count
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

from cake.replay import native_worker
from examples.scoped_handoff import OPEN, source as scoped_source
from runtime import clock_section, environment_witness, section_view
from runtime.capsule_store import digest, packed
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.resident import Store


ISSUER, RELAY, RECIPIENT = 31, 47, 83
OWNER, SECTION, SPONSOR = 1, 20, 30
TOKEN = "abcd" * 16
METHODS = list(section_view.METHODS)


class SectionInterfaceTest(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)
        self.kernel = native_worker()
        self.members = {}
        self.tickets = {}
        self.branches = count(100)
        for world in (ISSUER, RELAY, RECIPIENT):
            path = self.directory / f"{world}.sqlite"
            member = local_member(world, path)
            member["argv"].extend(["--kernel", str(self.kernel)])
            self.members[world] = member
            with closing(Store(path, world, NativeKernel(self.kernel))) as store:
                boot = store.turn({"op": "start-scoped", "branch": OWNER, "source": scoped_source(),
                                   "live_policy": OPEN, "replay_policy": OPEN})
                self.tickets[world] = boot["ticket"]
                # Seed the input to the native view projector. Transport should
                # never need the issuer's clock, proof token, or archived route.
                with store.transaction():
                    environment_witness.insert(store, {
                        "kind": clock_section.KIND, "world": world, "root": SECTION,
                        "owner": {"branch": OWNER, "ticket": boot["ticket"]},
                        "labels": [0], "classes": [{"representative": 0, "selected": True,
                                                    "status": 3, "rows": [[0, True, TOKEN]]}],
                        "proofs": {TOKEN: {"route": [8999]}},
                    })

    def publish(self, mesh, world, root=SPONSOR, *, methods=METHODS, portable=True):
        roster = [{"name": 20, "point": 0, "reading": True, "origin": {"token": TOKEN, "as": 908},
                   "path": [{"token": TOKEN, "offset": 0, "index": 6, "as": 73},
                            {"token": TOKEN, "offset": 0, "index": 2, "as": 71}]},
                  {"name": 4, "point": 0, "reading": False}]
        return mesh.invoke(world, {"op": "publish-section-view", "root": root, "section": SECTION,
                                   "roster": roster, "methods": methods, "portable": portable})

    def read(self, mesh, world, root, method, argument):
        return mesh.invoke(world, {
            "op": "start-environment-query", "branch": next(self.branches),
            "source": {"leaves": {method: section_view.METHODS[method]}, "programs": []},
            "query": method, "argument": argument,
            "cut": [{"query": method, "section_view": {"world": world, "root": root, "method": method}}],
        })["value"]

    def test_foreign_child_and_grandchild_only_receive_the_new_names(self):
        with Mesh({w: self.members[w] for w in (ISSUER, RELAY)}) as mesh:
            self.publish(mesh, ISSUER)
            self.publish(mesh, RELAY)
            mesh.copy_section_interface(ISSUER, SPONSOR, RELAY, 40, SPONSOR)
        # Start fresh processes. The issuer is offline for the entire relay.
        with Mesh({w: self.members[w] for w in (RELAY, RECIPIENT)}) as mesh:
            child = {"name": 4, "from": 20, "reading": True, "origin": {"expect": 908, "as": 501},
                     "path": [{"index": 2, "from": 6, "expect": 73, "as": 0}]}
            mesh.invoke(RELAY, {"op": "derive-section-view", "root": 41, "parent": 40,
                                "program": [child], "methods": METHODS, "portable": True})
            self.assertEqual(self.read(mesh, RELAY, 41, "origin", 4), [True, 501])
            self.publish(mesh, RECIPIENT, methods=["slot", "member", "step"])
            copied = mesh.copy_section_interface(RELAY, 41, RECIPIENT, 42, SPONSOR)
            self.assertEqual(mesh.copy_section_interface(RELAY, 41, RECIPIENT, 42, SPONSOR), copied)
        with closing(Store(self.directory / f"{RECIPIENT}.sqlite", RECIPIENT, NativeKernel(self.kernel))) as store:
            # Check the exact row this recipient can relay after its sponsor
            # strips the reading and origin.
            envelope = store.turn({"op": "seal-section-interface", "root": 42})
            image = {"format": "section-interface/1", "donor": [RECIPIENT, 42],
                     "portable": True, "methods": [0, 1, 4], "rows": [[4, 0, None, [[2, 0]]]]}
            self.assertEqual(envelope, {"image": image, "sha256": digest(image)})
            stored = store.one("SELECT binding FROM section_views WHERE root=?", "42")
            self.assertEqual(stored["rows"], image["rows"])
            self.assertEqual(stored["donor"], [RELAY, 41])
        with Mesh({RECIPIENT: self.members[RECIPIENT]}) as mesh:
            self.assertEqual(self.read(mesh, RECIPIENT, 42, "member", 20), False)
            self.assertEqual(self.read(mesh, RECIPIENT, 42, "step", [4, 2]), [True, 0])
            self.assertEqual(self.read(mesh, RECIPIENT, 42, "step", [4, 6]), [False, 0])
            grandchild = {"name": 0, "from": 4, "path": [{"index": 7, "from": 2, "expect": 0, "as": 55}]}
            method = {"op": "derive-section-view", "root": 43, "parent": 42,
                      "program": [grandchild], "methods": ["slot", "member", "step"], "portable": True}
            mesh.invoke(RECIPIENT, method)
            self.assertEqual(self.read(mesh, RECIPIENT, 43, "slot", 0), [True, 0])
            self.assertEqual(self.read(mesh, RECIPIENT, 43, "step", [0, 7]), [True, 55])
            with self.assertRaises(ValueError):
                mesh.invoke(RECIPIENT, dict(method, root=44, program=[dict(grandchild,
                    origin={"expect": 501, "as": 99})]))
            mesh.invoke(RECIPIENT, {"op": "set-scoped-authority", "branch": OWNER,
                                    "ticket": self.tickets[RECIPIENT], "live_policy": OPEN, "replay_policy": OPEN})
        with Mesh({RECIPIENT: self.members[RECIPIENT], RELAY: self.members[RELAY]}) as mesh:
            with self.assertRaises(ValueError):
                self.read(mesh, RECIPIENT, 43, "step", [0, 7])
            with self.assertRaises(ValueError):
                mesh.copy_section_interface(RECIPIENT, 43, RELAY, 45, SPONSOR)
            self.assertEqual(self.read(mesh, RELAY, 41, "origin", 4), [True, 501])
            with self.assertRaises(ValueError):
                mesh.copy_section_interface(RELAY, 41, RECIPIENT, 46, SPONSOR)
            self.assertIsNone(mesh.invoke(RECIPIENT, {"op": "root-info", "root": 46}))

    def test_copy_needs_portability_and_both_roster_permissions(self):
        with Mesh(self.members) as mesh:
            self.publish(mesh, ISSUER)
            self.publish(mesh, RELAY, portable=False)
            self.publish(mesh, RECIPIENT)
            mesh.copy_section_interface(ISSUER, SPONSOR, RELAY, 40, SPONSOR)
            self.assertEqual(self.read(mesh, RELAY, 40, "reading", 20), 3)
            with self.assertRaises(ValueError):
                mesh.copy_section_interface(RELAY, 40, RECIPIENT, 41, SPONSOR)
            # A terminal recipient can accept custody with an empty method set.
            self.publish(mesh, RECIPIENT, 42, methods=[], portable=False)
            mesh.copy_section_interface(ISSUER, SPONSOR, RECIPIENT, 43, 42)
            with self.assertRaisesRegex(ValueError, "outside the installed interface"):
                self.read(mesh, RECIPIENT, 43, "slot", 0)
            for root, methods in [(50, ["slot", "reading"]), (51, ["member", "reading"])]:
                with self.subTest(methods=methods):
                    with self.assertRaisesRegex(ValueError, "enumerable roster"):
                        self.publish(mesh, ISSUER, root, methods=methods, portable=True)
                    self.publish(mesh, ISSUER, root, methods=methods, portable=False)
                    with self.assertRaises(ValueError):
                        mesh.copy_section_interface(ISSUER, root, RECIPIENT, root, SPONSOR)
            with self.assertRaisesRegex(ValueError, "private"):
                mesh.invoke(ISSUER, {"op": "seal-section-interface", "root": SPONSOR})

    def test_each_offline_recipient_answers_under_its_own_sponsor(self):
        archive = self.directory / "sealed-interface.json"
        with Mesh(self.members) as mesh:
            self.publish(mesh, ISSUER)
            self.publish(mesh, RELAY, methods=["slot", "member", "origin"])
            self.publish(mesh, RECIPIENT)
            mesh.copy_section_interface(ISSUER, SPONSOR, RELAY, 40, SPONSOR)
            # Retain the addressed custodian's original reply for cold install.
            with closing(Store(self.directory / f"{ISSUER}.sqlite", ISSUER, NativeKernel(self.kernel))) as store:
                sealed = store.turn({"op": "seal-section-interface", "root": SPONSOR})
                self.assertEqual(sealed["image"]["rows"],
                                 [[20, 3, 908, [[2, 71], [6, 73]]], [4, 0, None, []]])
                archive.write_text(packed(sealed), encoding="utf-8")
            mesh.invoke(ISSUER, {"op": "set-scoped-authority", "branch": OWNER,
                                 "ticket": self.tickets[ISSUER], "replay_policy": OPEN, "live_policy": OPEN})
            with self.assertRaises(ValueError):
                mesh.copy_section_interface(ISSUER, SPONSOR, RELAY, 40, SPONSOR)
        with Mesh({w: self.members[w] for w in (RELAY, RECIPIENT)}) as mesh:
            self.assertEqual(self.read(mesh, RELAY, 40, "origin", 20), [True, 908])
            mesh.copy_section_interface(RELAY, 40, RECIPIENT, 41, SPONSOR)
            mesh.invoke(RELAY, {"op": "set-scoped-authority", "branch": OWNER,
                                "ticket": self.tickets[RELAY], "replay_policy": OPEN, "live_policy": OPEN})
            with self.assertRaises(ValueError):
                self.read(mesh, RELAY, 40, "origin", 20)
        with closing(Store(self.directory / f"{RECIPIENT}.sqlite", RECIPIENT, NativeKernel(self.kernel))) as store:
            installed = store.turn({"op": "install-section-interface", "root": 61, "sponsor": SPONSOR,
                                    "donor": [ISSUER, SPONSOR],
                                    "envelope": json.loads(archive.read_text(encoding="utf-8"))})
            self.assertEqual(installed, {"kind": section_view.KIND, "world": RECIPIENT, "root": 61})
        with Mesh({RECIPIENT: self.members[RECIPIENT]}) as mesh:
            self.assertEqual([self.read(mesh, RECIPIENT, 61, "slot", i) for i in range(3)],
                             [[True, 20], [True, 4], [False, 0]])
            self.assertEqual(self.read(mesh, RECIPIENT, 61, "reading", 20), 3)
            self.assertEqual(self.read(mesh, RECIPIENT, 61, "step", [20, 6]), [True, 73])
            self.assertEqual(self.read(mesh, RECIPIENT, 41, "origin", 20), [True, 908])
            with self.assertRaises(ValueError):
                self.read(mesh, RECIPIENT, 41, "reading", 20)

    def test_even_a_rehashed_malformed_envelope_cannot_create_a_view(self):
        with Mesh(self.members) as mesh:
            self.publish(mesh, RECIPIENT)
        with closing(Store(self.directory / f"{RECIPIENT}.sqlite", RECIPIENT, NativeKernel(self.kernel))) as store:
            public = {"format": "section-interface/1", "donor": [1, 52], "portable": True,
                      "methods": [0, 1, 4], "rows": [[4, 0, None, [[2, 0], [7, 3]]]]}
            for change in ({"rows": [[4, 3, None, []]]}, {"rows": [[4, 0, 0, []]]},
                           {"rows": [[4, 0, None, [[7, 1], [2, 3]]]]},
                           {"rows": [[4, 0, None, [[2, 1], [2, 3]]]]},
                           {"donor": [True, 52]}, {"donor": [1, 51]}):
                with self.subTest(change=change):
                    image = dict(public, **change)
                    install = {"op": "install-section-interface", "root": 52, "sponsor": SPONSOR,
                               "donor": [1, 52], "envelope": {"image": image, "sha256": digest(image)}}
                    with self.assertRaises(ValueError):
                        store.turn(install)
                    self.assertIsNone(store.one("SELECT content FROM roots WHERE id=?", "52"))
                    self.assertIsNone(store.one("SELECT binding FROM section_views WHERE root=?", "52"))
