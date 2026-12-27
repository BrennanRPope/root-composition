"""Save a figure, drawn with matplotlib or Pillow, as a 256-colour palette PNG: the repo's figure rule.

Only 256-colour figures go into the repo, saved that way when they are made (docs/DECISIONS.md, Dec 16, 2026).
There is one copy of the saver for every figure script, so the rule lives in one place. A figure script imports it with

    import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
    from figure_save import save_small

and calls save_small(fig, path, dpi=..., bbox_inches=...) where it would call fig.savefig. For a picture drawn with
Pillow, save_small(image, path) takes the image itself. The path is
appended, not put first, so a script's own modules still win over tools/. CONTRIBUTING.md, "How to add a
topic", step 4, has the same lines; tools/shrink_figures.py --check is the backstop.

Words that run over each other can't be read, so save_small also looks for them in a matplotlib figure and prints a
warning that names them. A script that wants to stop instead can check that overlapping_words(fig) is empty.
"""
import io
import sys

from PIL import Image


def overlapping_words(fig, slack=1.0):
    """The pairs of texts in a matplotlib figure that are drawn over each other by more than slack pixels, as they
    will be seen: hidden and empty texts and tick labels outside the axes are left out. A drawing that isn't a matplotlib
    figure, such as tools/draw_small.py's Canvas, keeps no list of its texts, so none are named for it."""
    if not hasattr(fig, "canvas"):
        return []
    from matplotlib.text import Text
    fig.canvas.draw()
    ink, ticks, drawn = fig.canvas.get_renderer(), set(), set()
    for ax in fig.axes:
        for axis in (ax.xaxis, ax.yaxis):
            shown = set(map(id, axis._update_ticks())) if ax.axison and axis.get_visible() else set()
            for t in axis.get_major_ticks() + axis.get_minor_ticks():
                for w in (t.label1, t.label2):
                    ticks.add(id(w)); drawn.update([id(w)] if id(t) in shown else [])
            if not (ax.axison and axis.get_visible()): ticks.add(id(axis.label))
    words = [t for t in fig.findobj(Text) if t.get_visible() and t.get_text().strip() and (id(t) not in ticks or id(t) in drawn)]
    boxes = [(t.get_text().replace("\n", " "), t.get_window_extent(ink)) for t in words]
    return [(a, b) for i, (a, p) in enumerate(boxes) for b, q in boxes[:i]
            if min(p.x1, q.x1) - max(p.x0, q.x0) > slack and min(p.y1, q.y1) - max(p.y0, q.y0) > slack]


def save_small(fig, path, **kw):
    """Save fig at path as a 256-colour palette PNG. A Pillow image is saved as it is; anything else is drawn with
    fig.savefig, which gets the keyword arguments."""
    if isinstance(fig, Image.Image):
        if kw:
            raise TypeError(f"a Pillow image takes no savefig arguments: {', '.join(kw)}")
        image = fig
    else:
        for a, b in overlapping_words(fig):
            print(f"warning: words overlap in {path}: {a[:50]!r} and {b[:50]!r}", file=sys.stderr)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", **kw)
        image = Image.open(buf)
    image.convert("RGB").quantize(256).save(path, optimize=True)
