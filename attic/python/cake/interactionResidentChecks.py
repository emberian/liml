"""Release checks through the standalone native resident compiler and replay worker."""
import unittest

from cake.interactionResidentBackend import CheckedResidentMachine


# Source has two controls. Wire has two local controls, switches from the
# first to the second on tag 7, and exposes a different label in each.
SOURCE = [2, 10, 1, 1, 3, 1, 1, 11, 0, 1, 5, 0, 0]
WIRE = [2,
        2, 10, 100, 1, 7, 3, 1, 11, 101, 1, 8, 5, 0,
        2, 10, 200, 1, 9, 3, 0, 11, 201, 1, 10, 5, 0]
STACK = [1, *WIRE]
FIRST = [100, 1, 1, 7, 1]
NEXT = [201, 0, 1, 10, 0]
FIRE = [*FIRST, 7, 1, 42]
ACK = [*NEXT, 10, 0]


class NativeResidentTests(unittest.TestCase):
    def setUp(self):
        self.ask = self.enterContext(CheckedResidentMachine()).exchange

    def install(self):
        reply = self.ask([1, 0, *SOURCE, *STACK])
        self.assertEqual(reply[:2], [1, 0])
        code = reply[2:]
        self.assertEqual(code[0], 4)  # two source states times two wire states
        return code

    def test_compile_step_and_compose(self):
        code = self.install()
        self.assertEqual(self.ask([2, 0, *code]), [1, *FIRST])
        self.assertEqual(self.ask([3, 0, *code, *FIRE]), [1, 3, *NEXT])
        self.assertEqual(self.ask([3, 3, *code, *ACK]), [1, 0, *FIRST])
        self.assertEqual(self.ask([4, *STACK, 0]), [1, *STACK])
        self.assertEqual(self.ask([1, 1, *SOURCE, *STACK])[:2], [1, 2])

    def test_replay_and_exact_receiving_cut(self):
        code = self.install()
        tape = [2, *FIRE, *ACK]
        self.assertEqual(self.ask([5, 0, *code, *tape]), [1, 0])
        self.assertEqual(self.ask([6, 0, *code, 2, 0, *FIRE, 3, *ACK, *tape]), [1, 0])
        # Identical offer and payload with the wrong source PC cannot authorize.
        self.assertEqual(self.ask([6, 0, *code, 2, 0, *FIRE, 0, *ACK, *tape]), [0, 1, 3, 2])
        # Full offered type is checked before the receiver's whitelist.
        self.assertEqual(self.ask([5, 0, *code, 2, *FIRE, *FIRE]), [0, 1, 3, 1])
        self.assertEqual(self.ask([5, 0, *code, 1, *FIRST, 7, 0]), [0, 0, 0, 3])

    def test_large_label_survives_both_native_directions(self):
        label = 10 ** 4400 + 3
        one_state = [1, label, 1, 0]
        self.assertEqual(self.ask([2, 0, *one_state]), [1, label, 1, 0])

    def test_certificate_covers_both_reached_worlds(self):
        code = self.install()
        # The public contract follows departure to world 1 and arrival back to 0.
        contract = [1, 2, 1, *FIRST, 1, 1, *NEXT, 0]
        relation = [2, 0, 0, 3, 1]
        self.assertEqual(self.ask([7, 0, 0, *code, *contract, *relation]), [1])
        self.assertEqual(self.ask([7, 3, 1, *code, *contract, *relation]), [1])
        self.assertEqual(self.ask([7, 0, 0, *code, *contract, 1, 0, 0]), [0])
        self.assertEqual(self.ask([7, 0, 0, *code, *contract, *relation, 0]), [])

    def test_rejects_invalid_images_and_extra_bytes(self):
        self.assertEqual(self.ask([5, 9, *SOURCE, 0]), [0, 0, 9, 0])
        for row in ([], [44], [0, 0], [3, 0], [1, 2, *SOURCE, *STACK],
                    [1, 0, *SOURCE, *STACK, 0], [5, 0, *SOURCE, 0, 99]):
            self.assertEqual(self.ask(row), [], row)
        self.assertEqual(self.ask([0]), [18, 1])


if __name__ == "__main__":
    unittest.main()
