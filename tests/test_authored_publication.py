"""Exercise Publication.use through an imported handle and independent lexical provider."""
from dataclasses import replace
import unittest

from cake.replay import native_worker
from calculus.authored_client import compile_client
from calculus.authored_resident import BITS, WIRE, compile_words
from examples.authored_publication import PRODUCER, client_words, cluster
from runtime.language import NativeKernel
from runtime.operation_program import OperationProgram, decode_value, encode_value
from runtime.scoped_operations import decode_export_with_value
from runtime.vat import Refused
from tests.test_authored_resident import OPEN_PROGRAM


class Publication(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = NativeKernel(native_worker())

    def test_three_vat_nested_call_matches_the_checked_separate_client(self):
        for packet in (False, True):
            with self.subTest(packet=packet):
                owner, remote, wire, peer_wire = cluster(self.kernel)
                publication = compile_words(PRODUCER).publish(owner, wire, False)
                offer = publication.offer.transfer(owner, remote)
                client = compile_client(client_words(packet), 1, 1)
                report = client.use(remote, peer_wire, offer)
                self.assertFalse(offer.suggested)
                self.assertFalse(offer.world)
                self.assertFalse(report.world)
                self.assertEqual(report.result, (not packet, True))
                physical, local, last = report.calls
                held, local_wire = local.children
                first_wire, = held.children
                final_wire, = last.children
                self.assertEqual([c.binding for c in (held, last)], [offer.binding] * 2)
                self.assertNotEqual(local.binding, held.binding)
                self.assertEqual(local.binding.provider, remote.address)
                self.assertEqual(held.binding.provider, owner.address)
                # The inherited call inside the forwarding method supplies the *new*
                # cut and its own argument, even though the producer suggested false.
                self.assertEqual(decode_value(BITS, held.question[-1]), (True, True))
                self.assertEqual(decode_value(BITS, last.question[-1]), (False, not packet))
                physical_calls = (physical, first_wire, local_wire, final_wire)
                self.assertEqual([decode_value(WIRE, c.question[-1]) for c in physical_calls],
                                 [(True, (False, True)), (False, (True, True)),
                                  (False, (True, True)), (False, (True, not packet))])
                self.assertEqual([c.binding for c in physical_calls], [wire] * 4)

    def test_private_prefix_selects_and_closes_method_before_export(self):
        selected = compile_words(OPEN_PROGRAM, arity=1)
        for setting in (False, True):
            with self.subTest(setting=setting):
                owner, remote, wire, peer_wire = cluster(self.kernel)
                created = selected.publish(owner, wire, False, [setting])
                self.assertEqual(created.packet, setting)
                self.assertEqual(created.captured_key, not setting)
                self.assertEqual(created.offer.suggested, setting)
                self.assertEqual(created.offer.world, setting)
                prefix, = created.producer_calls
                self.assertEqual(decode_value(WIRE, prefix.question[-1]), (setting, (False, setting)))
                implementation = created.implementation(owner)
                self.assertIn((False, setting), implementation["inputs"].values())
                self.assertEqual(implementation["operations"]["wire"], wire)
                provider = OperationProgram.from_source(implementation["source"])
                self.assertEqual(provider.input_types["call"], BITS)
                self.assertEqual(provider.result_type, WIRE)
                with self.assertRaises(Refused):
                    created.implementation(remote)
                before = len(remote.imports)
                offer = created.offer.transfer(owner, remote)
                self.assertEqual(len(remote.imports), before + 1)
                sent = remote.imports[-1]
                self.assertEqual((sent.sender, sent.recipient), (owner.address, remote.address))
                self.assertEqual(sent.words, (2, 1, 1, encode_value(BITS, (setting, setting)), *offer.binding.words()))
                self.assertEqual(decode_export_with_value(sent.words),
                                 (offer.binding, (BITS, (setting, setting))))
                with self.assertRaises(Refused):
                    decode_export_with_value((*sent.words, 0))
                # A holder cannot substitute the metadata of another offer while
                # retaining this installed name, on forwarding or on local use.
                fabricated = replace(offer, suggested=not setting)
                with self.assertRaisesRegex(Refused, "frozen installation"):
                    fabricated.transfer(remote, owner)
                with self.assertRaisesRegex(Refused, "frozen installation"):
                    compile_client([0, 1, 0, 1, 0], 1, 1).use(remote, peer_wire, fabricated)
                # The report reads this particular invocation, using the
                # opposite of the offered argument and an unrelated call cut.
                words = [2, 0, 0, int(not setting), 0, 1, 0, 1, 1]
                client = compile_client(words, 1, 1)
                got = client.run(remote, peer_wire, (offer.binding,), not setting, [offer.suggested])
                call, = got.calls
                self.assertEqual(decode_value(BITS, call.question[-1]), (not setting, not setting))
                self.assertEqual(got.world, not setting)
                self.assertEqual(got.result, (not setting, not setting))
                owner.evaluate({"withdraw": "service"}, operations={"service": created.offer.binding})
                with self.assertRaises(Refused):
                    client.use(remote, peer_wire, offer)
                with self.assertRaises(Refused):
                    created.implementation(owner)

    def test_denied_export_delivers_neither_attachment_nor_binding(self):
        owner, remote, wire, _ = cluster(self.kernel)
        created = compile_words(PRODUCER).publish(owner, wire, False)
        before = tuple(remote.imports)
        owner.fabric.authorize = lambda action, *_: action != "export"
        with self.assertRaises(Refused):
            created.offer.transfer(owner, remote)
        self.assertEqual(tuple(remote.imports), before)
        self.assertNotIn(created.offer.binding, remote.known)

    def test_operation_scope_and_unsupported_provider_installs(self):
        for words in ([2, 1, 0, 0, 0, 0, 0, 0, 1], [4, 1, 0, 0, 4],
                      [*client_words(False), 8], [0, 1, 1, 0, 0]):
            with self.subTest(words=words), self.assertRaises(Refused):
                compile_client(words, 1, 1)
