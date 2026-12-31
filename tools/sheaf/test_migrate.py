"""Exercise the frozen inventories and failure cases without model access."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import tarfile
import tempfile
import unittest

import inventory
import migrate
from records import DATA, PAPERS, decode, lines, order, read, rows, sha, unique

BASE = DATA / "migration"


class HistoryTests(unittest.TestCase):
    def test_private_files_are_never_extracted(self):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "trial.tar"
            with tarfile.open(f, "w") as tar:
                entry = tarfile.TarInfo("dag/nodes/X.json")
                entry.type = tarfile.SYMTYPE
                entry.linkname = "../../../private"
                tar.addfile(entry)
            with self.assertRaisesRegex(ValueError, "Unsafe member"):
                migrate.snapshot(f)

    def test_history_counts_attempts_after_the_last_transition(self):
        def event(a, name, role="proof"):
            return dict(attempt=a, node="Example", goal="a" * 64,
                        provider="kimi", event=name, role=role)
        history = [event("1", "planned"), event("1", "submitted"), event("1", "rejected"),
                   event("1", "rejected"), event("2", "service_failed"), event("3", "candidate"),
                   event("4", "statement_draft", "statement")]
        proof, statement = migrate.summarize(history)
        self.assertEqual(proof["outcomes"], {"rejected": 1, "service_failed": 1, "candidate": 1})
        self.assertEqual(statement["outcomes"], {"statement_draft": 1})
        with self.assertRaisesRegex(ValueError, "changed identity"):
            migrate.summarize(history + [event("4", "submitted")])

    def test_reject_duplicate_or_partial_inputs(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            decode('{"id":"X","id":"Y"}')
        with self.assertRaisesRegex(ValueError, "Cycle"):
            order({"a": ["b"], "b": ["a"]})
        with self.assertRaisesRegex(ValueError, "Missing dependency"):
            order({"a": ["missing"]})

    def test_saved_graph(self):
        meta = read(BASE / "sources.json")
        for filename, digest in meta["sha256"].items():
            self.assertEqual(sha((BASE / filename).read_bytes()), digest)
        graph = unique((n["id"], n) for n in lines(BASE / "imported.jsonl"))
        by_name = defaultdict(set)
        for r in rows(PAPERS / "replays.tsv"):
            by_name[r["module"], r["declaration"]].add(r["batch"])
        order({k: d["stmt_deps"] + d["proof_deps"] +
               [v for p in d["proof"] for v in p["uses"]] for k, d in graph.items()})
        seen = Counter()
        for node in graph.values():
            h = node["historical"]
            origin = h["workspace"]
            seen[origin, "nodes"] += 1
            if "lean" in node:
                self.assertFalse(h.get("pending_publication"))
                owner = node["lean"]
                existing = by_name[owner["module"], owner["declaration"]]
                self.assertTrue(existing and set(h["batches"]) <= existing)
                seen[origin, "linked"] += 1
            if h.get("pending_publication"):
                seen[origin, "pending"] += 1
        for row in lines(BASE / "prior.jsonl"):
            seen[row["workspace"], "attempts"] += sum(row["outcomes"].values())
        for (src, key), value in seen.items():
            self.assertEqual(value, meta[src][key])

    def test_preserve_original_counts(self):
        data = read(BASE / "baseline.json")
        self.assertEqual(data["paper_entries"]["count"], 285)
        self.assertEqual(data["remaining_results"]["count"], 94)
        self.assertEqual(data["replay_identities"]["count"], 29739)
        self.assertEqual(inventory.series(["x", "y"]), inventory.series(["y", "x"]))
        self.assertNotEqual(inventory.series(["x", "y"]), inventory.series(["y"]))


if __name__ == "__main__":
    unittest.main()
