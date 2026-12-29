"""Focused tests for the published theorem attribution ledger."""

from pathlib import Path
import tempfile
import unittest

import authors


TEXT = """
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

    def test_jams_scope(self):
        path = self.root / "lean/CombUnipotent/Theory/JAMSExample.lean"
        path.parent.mkdir()
        path.write_text(TEXT.replace("BMSZ.Counting.Analytic", "BMSZ.Theory.Paper.JAMS.Family"))
        row = dict(self.row(), module="CombUnipotent.Theory.JAMSExample",
                   declaration="BMSZ.Theory.Paper.JAMS.Family.first")
        self.assertEqual(authors.audit([row], root=self.root)["Kimi"]["theorems"], 1)
        for wrong in (dict(row, module=self.row()["module"]),
                      dict(row, declaration=self.row()["declaration"]),
                      dict(row, module="CombUnipotent.Theory.PaperTheorem")):
            with self.assertRaisesRegex(ValueError, "Unexpected module"):
                authors.audit([wrong], root=self.root)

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


if __name__ == "__main__":
    unittest.main()
