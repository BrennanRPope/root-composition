"""Save a matplotlib figure as a 256-colour palette PNG: the repo's figure rule.

Brennan, Dec 16, 2026: "put only the 256 color figures into the repo ... Whenever you're generating the
figures". One copy of the saver for every figure script (Brennan, Dec 17, 2026: "anytime we see an
inconsistency or an opportunity for centralization, I want to take it"). A figure script imports it with

    import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
    from figure_save import save_small

and calls save_small(fig, path, dpi=..., bbox_inches=...) where it would call fig.savefig. The path is
appended, not put first, so a script's own modules still win over tools/. CONTRIBUTING.md, "How to add a
topic", step 4, has the same lines; tools/shrink_figures.py --check is the backstop.
"""
import io

from PIL import Image


def save_small(fig, path, **kw):
    """Save fig at path as a 256-colour palette PNG; keyword arguments go to fig.savefig."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)
