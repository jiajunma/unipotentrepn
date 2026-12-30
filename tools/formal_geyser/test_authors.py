"""Focused tests for the published theorem attribution ledger."""

from itertools import permutations
from pathlib import Path
import subprocess
import tempfile
import unittest

import authors


TEXT = """
namespace BMSZ.Counting.Analytic

/-- A comment outside the counted body. -/
theorem first (x : Nat) :
    x = x := by
  -- Explain the proof.

  rfl -- end

theorem second : True := by trivial

end BMSZ.Counting.Analytic
"""


class AttributionTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.path = self.root / "lean/CombUnipotent/Analytic/Sample.lean"
        self.path.parent.mkdir(parents=True)
        self.path.write_text(TEXT)

    def row(self, name="first", client="kimi", initial="kimi"):
        body = authors.proof_record(TEXT, name)
        return dict(declaration=authors.NAMESPACE + name, module=authors.MODULE + "Sample",
                    first_client=initial, final_client=client, proof_sha256=body["proof_sha256"],
                    proof_lines=body["proof_lines"])

    def test_counts_per_client_and_model(self):
        first = self.row(client="codex-kimi", initial="codex-kimi")
        second = self.row("second", "codex")
        counts = authors.audit([first, second], root=self.root)
        self.assertEqual(counts["Kimi"], counts["codex-kimi"])
        self.assertEqual(counts["Kimi"]["proof_lines"], 1)
        self.assertEqual(counts["GPT"], dict(proof_lines=1, takeovers=1, theorems=1))
        self.assertEqual(counts["all"]["proof_lines"], 2)

    def test_eigenflag_scope(self):
        path = self.root / "lean/CombUnipotent/Orbit/Eigenflag/CartanDirections.lean"
        path.parent.mkdir(parents=True)
        path.write_text(TEXT.replace("BMSZ.Counting.Analytic", "BMSZ.Orbit.Eigenflag"))
        row = dict(self.row(), module="CombUnipotent.Orbit.Eigenflag.CartanDirections",
                   declaration="BMSZ.Orbit.Eigenflag.first")
        self.assertEqual(authors.audit([row], root=self.root)["Kimi"]["theorems"], 1)
        for wrong in (dict(row, module="CombUnipotent.Orbit.CartanDirections"),
                      dict(row, declaration="BMSZ.Orbit.first"),
                      dict(row, module="CombUnipotent.Orbit.Eigenflag.Other.CartanDirections")):
            with self.assertRaisesRegex(ValueError, "Unexpected module"):
                authors.audit([wrong], root=self.root)
        path.write_text(TEXT)
        with self.assertRaisesRegex(ValueError, "Wrong source namespace"):
            authors.audit([row], root=self.root)

    def test_compact_lift_scope(self):
        path = self.root / "lean/CombUnipotent/LeviExtension/BlockDivision.lean"
        path.parent.mkdir(parents=True)
        path.write_text(TEXT.replace("BMSZ.Counting.Analytic", "BMSZ.Theory.LeviExtension.CompactLift"))
        row = dict(self.row(), module="CombUnipotent.LeviExtension.BlockDivision",
                   declaration="BMSZ.Theory.LeviExtension.CompactLift.first")
        self.assertEqual(authors.audit([row], root=self.root)["Kimi"]["theorems"], 1)
        for wrong in (dict(row, module="CombUnipotent.LeviExtension"),
                      dict(row, declaration="BMSZ.Theory.LeviExtension.first"),
                      dict(row, module="CombUnipotent.LeviExtension.Other.BlockDivision")):
            with self.assertRaisesRegex(ValueError, "Unexpected module"):
                authors.audit([wrong], root=self.root)
        path.write_text(TEXT)
        with self.assertRaisesRegex(ValueError, "Wrong source namespace"):
            authors.audit([row], root=self.root)

    def test_jams_scope(self):
        path = self.root / "lean/CombUnipotent/Theory/JAMSExample.lean"
        path.parent.mkdir()
        path.write_text(TEXT.replace("BMSZ.Counting.Analytic", "BMSZ.Theory.Paper.JAMS.Family"))
        row = dict(self.row(), module="CombUnipotent.Theory.JAMSExample",
                   declaration="BMSZ.Theory.Paper.JAMS.Family.first")
        self.assertEqual(authors.audit([row], root=self.root)["Kimi"]["theorems"], 1)
        for wrong in (dict(row, module=self.row()["module"]),
                      dict(row, declaration=self.row()["declaration"]),
                      dict(row, declaration="BMSZ.Theory.Paper.JAMS.Other.first"),
                      dict(row, module="CombUnipotent.Theory.PaperTheorem")):
            with self.assertRaisesRegex(ValueError, "Unexpected module"):
                authors.audit([wrong], root=self.root)

    def test_jams_namespaces_are_distinct(self):
        path = self.root / "lean/CombUnipotent/Theory/JAMSPaper.lean"
        path.parent.mkdir()
        ns = "BMSZ.Theory.Paper.JAMS"
        row = dict(self.row(), module="CombUnipotent.Theory.JAMSPaper",
                   declaration=ns + ".first")
        family = dict(row, declaration=ns + ".Family.first")
        minimal = dict(row, declaration=ns + ".Minimal.first")
        for expected, wrong in permutations((row, family, minimal), 2):
            source = TEXT.replace("BMSZ.Counting.Analytic", expected["declaration"].rsplit(".", 1)[0])
            path.write_text(source)
            self.assertEqual(authors.audit([expected], root=self.root)["all"]["theorems"], 1)
            with self.assertRaisesRegex(ValueError, "Wrong source namespace"):
                authors.audit([wrong], root=self.root)
        path.write_text(TEXT + "\nnamespace " + ns + "\nend " + ns + "\n")
        with self.assertRaisesRegex(ValueError, "Wrong source namespace"):
            authors.audit([row], root=self.root)

    def test_rejects_tampering(self):
        row = self.row()
        for rows in [[row, row], [dict(row, first_client="codex")], [dict(row, proof_lines=90)],
                     [dict(row, proof_sha256="0"*64)], [dict(row, module="../escape")]]:
            with self.assertRaises(ValueError):
                authors.audit(rows, root=self.root)
        self.path.write_text(TEXT.replace("rfl", "exact rfl"))
        with self.assertRaisesRegex(ValueError, "Changed proof"):
            authors.audit([row], root=self.root)

    def test_fails_on_ambiguity(self):
        for text in ["", TEXT + TEXT, TEXT.replace("rfl", "/- comment -/ rfl")]:
            with self.assertRaises(ValueError):
                authors.proof_record(text, "first")

    def publish(self, *, ambiguous=False):
        def git(*args):
            return subprocess.check_output(["git", "-c", "user.name=Kimi",
                "-c", "user.email=kimi@formal-geyser.invalid", "-c", "commit.gpgsign=false",
                *args], cwd=self.root, text=True).strip()

        git("init", "-q")
        git("commit", "-q", "--allow-empty", "-m", "Base")
        if ambiguous:
            self.path.with_name("Another.lean").write_text(TEXT)
        git("add", "lean")
        git("commit", "-q", "-m", "Kimi | first", "-m", "FG-Client: kimi")
        rev = git("rev-parse", "HEAD")
        self.path.rename(self.path.with_name("Moved.lean"))
        self.path.write_text("-- Upstream uses this name for a different module.\n")
        git("add", "lean")
        git("commit", "-q", "-m", "Resolve module name collision")
        return dict(self.row(), series="translations", module=authors.MODULE + "Moved", commit=rev)

    def test_moved_module_checks_original_declaration(self):
        row = self.publish()
        self.assertEqual(authors.audit([row], root=self.root, git=True)["Kimi"]["theorems"], 1)
        self.path.with_name("Moved.lean").write_text(TEXT.replace("Nat", "Int"))
        with self.assertRaisesRegex(ValueError, "Changed declaration after move"):
            authors.audit([row], root=self.root, git=True)

    def test_moved_module_rejects_ambiguous_history(self):
        row = self.publish(ambiguous=True)
        with self.assertRaisesRegex(ValueError, "Ambiguous original file"):
            authors.audit([row], root=self.root, git=True)


if __name__ == "__main__":
    unittest.main()
