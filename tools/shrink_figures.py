#!/usr/bin/env python3
"""Keep the repo's figures small: save every PNG with a 256-colour palette.

Brennan, Dec 15, 2026, on the repo's size (each release copies the whole repo to Zenodo): "We may need to trim
large files or fully remove them if they are not absolutely necessary." Nearly all of the size was figures
saved in full colour, and the web pages that carry copies of them as base64. A matplotlib plot looks the same
with 256 colours and is about a quarter of the size, so this script stores every figure that way.

A figure whose colours would visibly change (a smooth rainbow shading, such as a domain-colouring plot, shows
bands) is kept in full colour and listed in tools/figures_full_colour.txt with the hash of its bytes.

    python3 tools/shrink_figures.py            # shrink new or full-colour figures, files and pictures baked into pages
    python3 tools/shrink_figures.py --check    # fail if a figure is full colour and not on the keep list (CI runs this),
                                               # or a script carries its own copy of the 256-colour saver

The check reads only each PNG's header, so it is quick. After making figures, run the script once and commit
what it changes; a folder with a SHA256SUMS needs it regenerated for the files that changed.
"""
import base64
import hashlib
import io
import re
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
KEEP = ROOT / "tools" / "figures_full_colour.txt"
THRESHOLD = 1.5        # largest mean colour change (0 to 255, per channel) that still counts as "looks the same"
MAX_SVG = 2_000_000    # an SVG this large should be saved as a PNG instead
EMBED = re.compile(r"data:image/png;base64,([A-Za-z0-9+/=]+)")
SMALL_TYPES = {0, 3, 4}  # PNG colour types: grey, palette, grey with alpha


def colour_type(data):
    return data[25] if data[:8] == b"\x89PNG\r\n\x1a\n" and len(data) > 25 else None


def sha(data):
    return hashlib.sha256(data).hexdigest()


def keep_list():
    if not KEEP.exists():
        return {}
    out = {}
    for line in KEEP.read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            h, where = line.split("\t", 1)
            out[h] = where
    return out


def shrink_bytes(data):
    """Return (new bytes, kept_full_colour). New bytes equal the old ones when nothing is gained."""
    from PIL import Image, ImageChops, ImageStat
    if colour_type(data) in SMALL_TYPES:
        return data, False
    im = Image.open(io.BytesIO(data))
    im.load()
    if im.mode in ("RGBA", "LA") and im.getchannel("A").getextrema() == (255, 255):
        im = im.convert("RGB")
    if im.mode == "RGBA":
        q = im.quantize(256, method=Image.Quantize.FASTOCTREE)
        ref, got = im, q.convert("RGBA")
    else:
        im = im.convert("RGB")
        q = im.quantize(256)
        ref, got = im, q.convert("RGB")
    change = max(ImageStat.Stat(ImageChops.difference(ref, got)).mean)
    buf = io.BytesIO()
    q.save(buf, "PNG", optimize=True)
    new = buf.getvalue()
    if change > THRESHOLD or len(new) >= len(data):
        return data, True
    return new, False


def tracked(pattern):
    """Files git tracks, and new files not yet added (unless .gitignore leaves them out).

    New files count too: a figure made after the last commit is not tracked until `git add`, and when only
    tracked files were read, running this before `git add` left the new figures full colour, which then
    turned main red once they were committed (six CI runs on Dec 15 and 16, 2026)."""
    r = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", pattern],
                       cwd=ROOT, capture_output=True, check=True)
    return sorted({ROOT / p for p in r.stdout.decode().split("\0") if p and (ROOT / p).is_file()})


def do_file(path):
    data = path.read_bytes()
    new, kept = shrink_bytes(data)
    if new != data:
        path.write_bytes(new)
    return str(path.relative_to(ROOT)), len(data), len(new), kept, sha(new)


def main():
    check = "--check" in sys.argv
    keep = keep_list()
    pngs, pages, svgs = tracked("*.png"), tracked("*.html"), tracked("*.svg")
    if check:
        bad = []
        for p in pngs:
            data = p.read_bytes()
            if colour_type(data) not in SMALL_TYPES and sha(data) not in keep:
                bad.append(str(p.relative_to(ROOT)))
        for page in pages:
            for i, m in enumerate(EMBED.finditer(page.read_text(encoding="utf-8", errors="replace"))):
                data = base64.b64decode(m.group(1))
                if colour_type(data) not in SMALL_TYPES and sha(data) not in keep:
                    bad.append(f"{page.relative_to(ROOT)} (picture {i + 1})")
        big = [f"{s.relative_to(ROOT)} ({s.stat().st_size / 1e6:.1f} MB)" for s in svgs if s.stat().st_size > MAX_SVG]
        for b in bad:
            print(f"full-colour figure not on tools/figures_full_colour.txt: {b}")
        for b in big:
            print(f"SVG over {MAX_SVG / 1e6:.0f} MB, save it as a PNG instead: {b}")
        # One saver for every figure script (Brennan, Dec 17, 2026: "anytime we see an inconsistency or an
        # opportunity for centralization, I want to take it"): a script imports tools/figure_save.py.
        own = ["tools/figure_save.py", "tools/shrink_figures.py"]
        copies = [str(p.relative_to(ROOT)) for p in tracked("*.py")
                  if str(p.relative_to(ROOT)) not in own and "quantize(256)" in p.read_text(encoding="utf-8", errors="replace")]
        for c in copies:
            print(f"own copy of the 256-colour saver, import save_small from tools/figure_save.py instead: {c}")
        if bad or big:
            print("Run python3 tools/shrink_figures.py and commit what it changes.")
        if copies:
            print("The import is two lines; tools/figure_save.py's docstring and CONTRIBUTING.md step 4 have them.")
        if bad or big or copies:
            sys.exit(1)
        print(f"All {len(pngs)} figures and the pictures in {len(pages)} pages are small or on the keep list.")
        return

    before = after = 0
    newkeep = {}
    with ProcessPoolExecutor() as ex:
        for rel, a, b, kept, h in ex.map(do_file, pngs, chunksize=8):
            before += a
            after += b
            if kept:
                newkeep[h] = rel
    by_hash = {sha(p.read_bytes()): p for p in pngs}
    for page in pages:
        text = page.read_text(encoding="utf-8")
        count = [0]

        def swap(m):
            count[0] += 1
            data = base64.b64decode(m.group(1))
            new, kept = shrink_bytes(data)
            if kept:
                newkeep[sha(new)] = f"{page.relative_to(ROOT)} (picture {count[0]})"
            return "data:image/png;base64," + base64.b64encode(new).decode()

        new_text = EMBED.sub(swap, text)
        if new_text != text:
            before += len(text.encode())
            after += len(new_text.encode())
            page.write_text(new_text, encoding="utf-8")
    del by_hash
    lines = ["# sha256\twhere  (figures kept in full colour because 256 colours would visibly change them;",
             "# written by tools/shrink_figures.py)"]
    for h, where in sorted({**{h: w for h, w in keep.items()}, **newkeep}.items(), key=lambda x: x[1]):
        lines.append(f"{h}\t{where}")
    KEEP.write_text("\n".join(lines) + "\n")
    print(f"figures and pages: {before / 1e6:.1f} MB -> {after / 1e6:.1f} MB; {len(newkeep)} kept in full colour")


if __name__ == "__main__":
    main()
