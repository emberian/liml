"""Canonical word framing for lexical closures and malformed nested blocks."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from calculus.function_codec import package_words, read_package


class FunctionCodecTests(unittest.TestCase):
    def test_canonical_closure_words(self):
        closure = {"pool": [[7, 19]],
                   "value": [2, {"arrow": ["Addr", "Script"]}, [2, [0, 0], [0, 1]], [[1, [1, 0]]]]}
        words = [0, 2, 4, 1, 2, 7, 19, 34, 2, 3, 8, 2, 2, 2, 1, 0, 2, 0, 0, 12, 2,
                 2, 4, 0, 1, 1, 0, 4, 0, 1, 1, 1, 9, 1, 7, 1, 1, 4, 1, 1, 1, 0]
        self.assertEqual(package_words(closure), words)
        self.assertEqual(read_package(words), closure)
        for end in range(len(words)):
            with self.subTest(end=end), self.assertRaises(ValueError):
                read_package(words[:end])
        with self.assertRaises(ValueError):
            read_package([*words, 0])

    def test_roundtrip_nested_values_and_every_term_constructor(self):
        number = 1 << 130
        tree = [2, [0, number], 1, 5, [1, [1, 0], [3, 11], [0]], [0]]
        env = [[0, tree], [1, [1, 1]], [2, "Script", [0, 0], []]]
        term = [6, [7, [4, [0, 0]], 2, 3, [5, [0, 0], [3, number]], [3, tree]],
                [2, [1, "Addr", [0, 0]], [4, [1, 0]]]]
        package = {"pool": [[], [number, 0], []], "value": [2, "Addr", term, env]}
        self.assertEqual(read_package(package_words(package)), package)

    def test_reject_wrong_counts_and_noncanonical_fields(self):
        package = {"pool": [], "value": [1, [1, 0]]}
        words = package_words(package)
        self.assertEqual(words, [0, 2, 1, 0, 7, 1, 1, 4, 1, 1, 1, 0])
        # Vary constructor tags, batch lengths, and nested scalar lengths independently.
        for index, replacement in ((0, 1), (1, 3), (2, 0), (3, 2**100), (5, 7), (6, 2),
                                   (7, 5), (8, 3), (9, 0), (10, 0), (10, 2), (11, False)):
            corrupted = list(words)
            corrupted[index] = replacement
            with self.subTest(index=index, replacement=replacement), self.assertRaises(ValueError):
                read_package(corrupted)
        for value in ([0, []], [1, [False, 2]], [2, {"arrow": ["Addr"]}, [0, 0], []],
                      [2, "Script", [5, [4, [0, 0]], [True]], []]):
            with self.subTest(value=value), self.assertRaises(ValueError):
                package_words(dict(package, value=value))
        with self.assertRaises(ValueError):
            package_words(dict(package, extra=True))


if __name__ == "__main__":
    unittest.main()
