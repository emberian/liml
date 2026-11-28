import unittest

from candle import common, observed_fiber as observed


class ObservedClasses(unittest.TestCase):
    def test_new_and_lost_classes_ignore_multiplicity_but_keep_first_observation_order(self):
        old = [[9, 7], [9, 2], [9, 7], [30, 1]]
        new = [[1, 8], [1, 2], [1, 4], [1, 8]]
        self.assertEqual(observed.difference(new, old), [8, 4])
        self.assertEqual(observed.difference(old, new), [7, 1])

    @unittest.skipUnless(common.configured(), "requires a real Candle verifier")
    def test_equal_observation_images_with_changed_sources_and_repeated_alternatives(self):
        old, new = [[7, 1], [7, 0]], [[1, 0], [88, 1]]
        scope = [54, 5, 73]
        certificate = observed.prove(scope, old, new)
        self.assertEqual((certificate["added"], certificate["lost"]), ([], []))
        with self.assertRaisesRegex(ValueError, "another cut, graph, or residual"):
            observed.verify(scope, old[::-1], new, certificate)
        with self.assertRaisesRegex(ValueError, "disagree"):
            observed.verify(scope, old, new, dict(certificate, added=[1]))

    def test_rejects_ambiguous_or_oversized_words_before_proof_construction(self):
        for pair in ([False, 0], [0, True], [0, -1], [0, 2**64], [0, 1, 2]):
            with self.assertRaises(ValueError):
                observed.prove([54, 5], [pair], [])
