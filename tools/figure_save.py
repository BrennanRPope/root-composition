"""Save a figure, drawn with matplotlib or Pillow, as a 256-colour palette PNG: the repo's figure rule.

Only 256-colour figures go into the repo, saved that way when they are made (docs/DECISIONS.md, Dec 16, 2026).
There is one copy of the saver for every figure script, so the rule lives in one place. A figure script imports it with

    import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
    from figure_save import save_small

and calls save_small(fig, path, dpi=..., bbox_inches=...) where it would call fig.savefig. For a picture drawn with
Pillow, save_small(image, path) takes the image itself. The path is
appended, not put first, so a script's own modules still win over tools/. CONTRIBUTING.md, "How to add a
topic", step 4, has the same lines; tools/shrink_figures.py --check is the backstop.
"""
import io

from PIL import Image


def save_small(fig, path, **kw):
    """Save fig at path as a 256-colour palette PNG. A Pillow image is saved as it is; anything else is drawn with
    fig.savefig, which gets the keyword arguments."""
    if isinstance(fig, Image.Image):
        if kw:
            raise TypeError(f"a Pillow image takes no savefig arguments: {', '.join(kw)}")
        image = fig
    else:
        buf = io.BytesIO()
        fig.savefig(buf, format="png", **kw)
        image = Image.open(buf)
    image.convert("RGB").quantize(256).save(path, optimize=True)
