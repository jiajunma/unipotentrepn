"""Offline import staging tests using a private Git tree and a stub package extractor."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from geyserkey import queue, verify


class ImportTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        repo = self.root / "repo"
        lean = repo / "lean"
        package = lean / "CombUnipotent"
        package.mkdir(parents=True)
        (lean / "lean-toolchain").write_text("pinned")
        (lean / "lakefile.toml").write_text('name = "Example"\n')
        (lean / "lake-manifest.json").write_text("{}")
        (lean / "CombUnipotent.lean").write_text("import CombUnipotent.A\n")
        (package / "A.lean").write_text("public import all CombUnipotent.B\nimport Mathlib\n")
        (package / "B.lean").write_text("def test := 1\n")
        (package / "Unused.lean").write_text("import CombUnipotent.Missing\n")
        (package / "Link.lean").symlink_to("B.lean")

        def git(*args):
            return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

        git("init", "-q")
        git("add", "lean")
        self.request = dict(project=str(repo), revision=git("write-tree"))
        (lean / "lean-toolchain").write_text("changed")
        (package / "B.lean").write_text("changed")
        (package / "Missing.lean").write_text("untracked")
        self.batch = dict(imports=["CombUnipotent", "CombUnipotent.B", "Std"])
        self.stage = Mock()
        self.enterContext(patch.dict(sys.modules, {"staging": SimpleNamespace(
            VALID=queue.MODULE, lines=str.splitlines)}))

    def test_concurrent_extraction_keeps_git_environment_and_pinned_closure(self):
        project = verify.project_config(self.root / "inputs", self.batch, self.request)
        barrier = Barrier(2, timeout=10)
        copy = verify.copy_imports

        def imports(*args):
            barrier.wait()
            copy(*args)

        def bootstrap(path):
            self.assertEqual(path, project)
            self.assertEqual((path / "lean-toolchain").read_text(), "pinned")
            self.assertEqual((path / "lake-manifest.json").read_text(), "{}")
            os.environ["PATH"] = "/invalid"
            barrier.wait()

        self.stage.bootstrap.side_effect = bootstrap
        with patch.dict(os.environ), patch.object(verify, "copy_imports", side_effect=imports):
            verify.prepare_imports(project, self.batch, self.request, self.stage, 2)
        self.stage.bootstrap.assert_called_once_with(project)
        self.assertEqual((project / "CombUnipotent/B.lean").read_text(), "def test := 1\n")
        self.assertEqual({str(p.relative_to(project)) for p in project.rglob("*.lean")},
                         {"FgTrial/Base.lean", "CombUnipotent.lean", "CombUnipotent/A.lean",
                          "CombUnipotent/B.lean"})

    def test_one_core_defers_package_extraction(self):
        project = verify.project_config(self.root / "inputs", self.batch, self.request)
        verify.prepare_imports(project, self.batch, self.request, self.stage, 1)
        self.assertTrue((project / "CombUnipotent/B.lean").is_file())
        self.stage.bootstrap.assert_not_called()

    def test_without_project_imports_skips_tree_index(self):
        batch = dict(imports=["Init", "Std", "Lean"])
        project = verify.project_config(self.root / "inputs", batch, self.request)
        with patch.object(verify, "copy_imports", side_effect=AssertionError):
            verify.prepare_imports(project, batch, self.request, self.stage, 4)
        self.assertFalse((project / "lake-manifest.json").exists())
        self.assertIn('name = "GeyserTrials"', (project / "lakefile.toml").read_text())
        self.stage.bootstrap.assert_not_called()

    def test_reject_missing_or_linked_import_even_after_bootstrap(self):
        for name in ("Missing", "Link", "Unused"):
            with self.subTest(name=name):
                batch = dict(imports=["CombUnipotent." + name])
                project = verify.project_config(self.root / name, batch, self.request)
                with self.assertRaisesRegex(ValueError, "missing_git_blob"):
                    verify.prepare_imports(project, batch, self.request, self.stage, 4)

    def test_extraction_failure_stops_staging(self):
        project = verify.project_config(self.root / "inputs", self.batch, self.request)
        self.stage.bootstrap.side_effect = ValueError("checksum")
        with self.assertRaisesRegex(ValueError, "checksum"):
            verify.prepare_imports(project, self.batch, self.request, self.stage, 4)


if __name__ == "__main__":
    unittest.main()
