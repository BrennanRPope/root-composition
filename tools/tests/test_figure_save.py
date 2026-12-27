"""Tests of tools/figure_save.py: what the one shared figure saver takes.   python3 -m unittest discover -s tools/tests"""
import importlib.util
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


@unittest.skipUnless(importlib.util.find_spec("PIL"), "the saver needs Pillow")
class Saver(unittest.TestCase):
    def saved(self, drawing):
        from PIL import Image
        import figure_save
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "a.png")
            figure_save.save_small(drawing, path)
            with Image.open(path) as im:
                return im.mode, im.size

    def test_a_canvas_from_draw_small_is_saved(self):
        import draw_small
        c = draw_small.Canvas(40, 30)
        c.text(2, 2, "a word")
        self.assertEqual(self.saved(c), ("P", (40, 30)))        # P: a palette of at most 256 colours

    def test_a_pillow_image_is_saved_at_its_own_size(self):
        from PIL import Image
        self.assertEqual(self.saved(Image.new("RGB", (7, 5), "white")), ("P", (7, 5)))

    @unittest.skipUnless(importlib.util.find_spec("matplotlib"), "needs matplotlib")
    def test_words_drawn_over_each_other_are_named(self):
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        import figure_save
        fig = plt.figure(figsize=(4, 4))
        fig.text(.1, .5, "one")
        fig.text(.1, .5, "two")
        fig.text(.1, .9, "far away")
        self.assertEqual(figure_save.overlapping_words(fig), [("two", "one")])
        plt.close(fig)


if __name__ == "__main__":
    unittest.main()
