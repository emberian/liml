import unittest

from candle import common, observed_fiber, observed_product


class ObservedProduct(unittest.TestCase):
    def test_equal_marginal_classes_can_have_disjoint_joint_classes(self):
        old, new = [[7, [0, 0]], [88, [1, 1]]], [[1, [0, 1]], [88, [1, 0]]]
        for axis in (0, 1):
            projections = [[[x, v[axis]] for x, v in rows] for rows in (old, new)]
            self.assertEqual(observed_fiber.difference(*projections), [])
            self.assertEqual(observed_fiber.difference(*reversed(projections)), [])
        self.assertEqual(observed_product._classes([54, 6], 2, old, new),
                         ([], [[0, 1], [1, 0]], [[0, 0], [1, 1]]))

    @unittest.skipUnless(common.configured(), "requires a real Candle verifier")
    def test_closed_sequent_binds_axis_order_and_large_component_words(self):
        huge = (1 << 64) - 1
        old, new = [[7, [huge, 1, huge]]], [[7, [huge, 1, huge]], [7, [1, huge, huge]]]
        cert = observed_product.prove([54, 6], 3, old, new)
        self.assertEqual((cert["added"], cert["lost"]), ([[1, huge, huge]], []))
        # Alter an old occurrence without changing either residual list.
        other = [[8, old[0][1]]]
        with self.assertRaisesRegex(ValueError, "another scope or occurrence graph"):
            observed_product.verify([54, 6], 3, other, new, cert)

    def test_rejects_malformed_axes_even_on_an_empty_graph(self):
        for arity in (0, True, observed_product.MAX_ARITY + 1):
            with self.assertRaises(ValueError):
                observed_product.prove([1], arity, [], [])
        for row in ([[8, [1]]], [[8, [True, 1]]], [[8, [2**64, 1]]]):
            with self.assertRaises(ValueError):
                observed_product.prove([1], 2, [], row)
