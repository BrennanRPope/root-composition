"""A small repo in a temporary folder, for testing a tool on it. Not a test itself. docs/TESTS.md.

A test class names the TOOLS to copy in and the FILES the repo starts with. Nothing in the real repo is changed.
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

REAL_TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class SmallRepo(unittest.TestCase):
    TOOLS = ()
    FILES = {}

    def setUp(self):
        self.root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.root)
        os.makedirs(os.path.join(self.root, "tools"))
        for tool in self.TOOLS:
            shutil.copy(os.path.join(REAL_TOOLS, tool), os.path.join(self.root, "tools", tool))
        for path, text in self.FILES.items():
            self.write(path, text)

    def write(self, path, text):
        full = os.path.join(self.root, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w", encoding="utf-8") as f:
            f.write(text)

    def read(self, path):
        with open(os.path.join(self.root, path), encoding="utf-8") as f:
            return f.read()

    def exists(self, path):
        return os.path.exists(os.path.join(self.root, path))

    def run_tool(self, tool, *args):
        """Run a tool there. Returns its exit code and everything it printed."""
        r = subprocess.run([sys.executable, "tools/" + tool, *args], cwd=self.root, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr
