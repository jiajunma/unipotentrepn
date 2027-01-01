"""Test the adapter with real induction and Counting owners on XMU."""
from __future__ import annotations

import os
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import graph
from records import DATA, ROOT, lines, read
import runtime
from test_graph import seed, split


def new_context():
    return dict(module="CombUnipotent.CountingProof.NewModule",
                namespace="BMSZ.Counting.Bad", declaration="BMSZ.Counting.Bad.newClaim",
                imports=["CombUnipotent.CountingProof.BadGL", "Mathlib.Data.Nat.Basic"],
                objects="Young diagrams with the specified parity.")


def existing():
    result = {}
    source = next(d for d in lines(DATA / "migration/imported.jsonl")
                  if d["id"] == "CovariantFibreEquiv")
    lean = dict(source["lean"])
    lean.pop("imports")
    item = seed(source["id"])
    item.update(lean=lean, source=source["source"], statement=source["statement"])
    item["bmsz"].update(mode="reuse", review="CFM3 example", evidence="ACPI23")
    result[item["id"]] = item
    for i, name in (("Valid", "valid_gl"), ("Uniform", "uniform")):
        node = seed(i)
        module = "CombUnipotent.CountingProof.BadGL"
        src = graph.module_file(module).read_text()
        head = "theorem " + name + " "
        stmt = head + src.split(head)[1].split(" := by")[0]
        node.update(statement=stmt, source="Counting 9.2",
                    lean=dict(module=module, declaration="BMSZ.Counting.Bad." + name,
                              statement=stmt))
        node["bmsz"].update(mode="reuse", review="Counting example", evidence="R111")
        result[i] = node
    return result


class RuntimeTest(unittest.TestCase):
    @unittest.skipUnless(runtime.DEFAULT_TEMPLATE.is_dir(), "Needs a pinned SHEAF template")
    def test_mixed_tools_are_rejected(self):
        profile = read(runtime.PROFILE)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel in profile["files"]:
                (root / rel).parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(runtime.DEFAULT_TEMPLATE / rel, root / rel)
            (root / "tools/tasks.py").write_text("")
            with self.assertRaisesRegex(ValueError, "Unknown or mixed"):
                runtime.install(root, root / "output")
            self.assertFalse((root / "output").exists())

    @unittest.skipUnless(runtime.DEFAULT_TEMPLATE.is_dir(), "Needs a pinned SHEAF template")
    def test_install_pipeline_and_reject_partial_backport(self):
        profile = read(runtime.PROFILE)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            installed = runtime.install(runtime.DEFAULT_TEMPLATE, root / "draft")
            for rel in ("tools/dispatch.py", "tools/sheaf_pipeline.sbatch", "tools/xmu_pipeline.py",
                        "tools/xmu_check.py", "tools/xmu_scope.py", "tools/xmu_translate.py"):
                self.assertEqual(installed[rel], profile["files"][rel])
            self.assertEqual((root / "draft/tools/kimi_guidance.py").read_bytes(),
                             Path(runtime.__file__).with_name("kimi_guidance.py").read_bytes())
            (root / "draft/tools/xmu_check.py").unlink()
            with self.assertRaisesRegex(ValueError, "Unknown or mixed"):
                runtime.install(root / "draft", root / "bad")
            self.assertFalse((root / "bad").exists())

    def test_missing_import_and_name(self):
        for update in ({"imports": ["CombUnipotent.Missing.Module"]},
                       {"namespace": "Other"}, {"module": "CombUnipotent/Bad"},
                       {"module": "CombUnipotent.CountingProof.BadGL"}):
            with self.assertRaises(ValueError):
                runtime.check_context(dict(new_context(), **update), ROOT)

    def test_owners(self):
        records = existing()
        self.assertEqual(len(runtime.owners(records)["read"]), 3)
        records["Uniform"]["bmsz"]["evidence"] = "BAD"
        with self.assertRaisesRegex(ValueError, "replay identity"):
            runtime.owners(records)
        records["Valid"]["lean"]["statement"] += " changed"
        with self.assertRaisesRegex(ValueError, "stale Lean"):
            runtime.owners(records)

    def test_writer(self):
        nodes = {i: seed(i) for i in ("New", "Other")}
        for i, node in nodes.items():
            node["bmsz"]["context"] = new_context()
            node["bmsz"]["context"]["declaration"] += i
        with self.assertRaisesRegex(ValueError, "Competing writers"):
            runtime.owners(nodes)
        self.assertEqual(list(runtime.owners({"New": nodes["New"]})["write"]),
                         ["CombUnipotent.CountingProof.NewModule"])

    def test_protected_source(self):
        with self.assertRaisesRegex(ValueError, "outside"):
            runtime.prepare(ROOT / "temp-draft", {}, [])
        with self.assertRaisesRegex(ValueError, "Restricted"):
            runtime.native(ROOT, "submit", "unreviewed")

    @unittest.skipUnless(os.environ.get("SLURM_JOB_PARTITION") == "cpu" and
                         runtime.DEFAULT_TEMPLATE.is_dir(), "Needs XMU SHEAF CPU allocation")
    def test_native(self):
        nodes = existing()
        nodes["New"] = split("New", ())
        nodes["New"]["bmsz"]["context"] = new_context()
        nodes["Other"] = seed("Other")
        targets = list(nodes)
        with TemporaryDirectory() as tmp:
            draft = Path(tmp) / "draft"
            result = runtime.prepare(draft, nodes, targets)
            profile = read(runtime.PROFILE)
            tools = read(draft / "coord/bmsz.json")["tools"]
            current = tools["tools/xmu_jobs.py"] == profile["files"]["tools/xmu_jobs.py"]
            config = read(draft / "coord/dispatch.json")
            self.assertEqual(config["kimi_slots"], 64 if current else 24)
            self.assertEqual(config["kimi_per_job"], 64 if current else 12)
            listed = {read(p)["id"] for p in (draft / "coord/tasks").glob("*.json")}
            self.assertEqual(listed,
                             {"s2-New", "s1-Other", "review-Valid", "review-Uniform",
                              "review-CovariantFibreEquiv"})
            # The native queue serializes the two reviews sharing BadGL.
            ready = {r["task"] for r in result["ready"]}
            self.assertEqual(len(listed - ready), 1)
            self.assertTrue(listed - ready <= {"review-Valid", "review-Uniform"})
            self.assertFalse((draft / "lean/.lake").exists())
            self.assertFalse((draft / "lean/Drafts").exists())
            path = graph.module_file(nodes["Valid"]["lean"]["module"], draft)
            self.assertFalse(path.samefile(ROOT / path.relative_to(draft)))
            self.assertEqual((draft / "lean/TargetsCheck.lean").read_text().count("import "), 2)
            self.assertFalse((draft / "coord/targets-confirmed").exists())
            with self.assertRaises(ValueError):
                runtime.prepare(draft, nodes, targets)
            subprocess.run([sys.executable, "-I", "-B", "-c", """
import sys
sys.path.insert(0, 'tools')
from xmu_routing import key_statement as is_key
assert is_key("definition", {}, [], [])
assert is_key("statement", {"node":"New"}, ["New"], [])
assert is_key("statement", {"node":"Key"}, [], ["Key"])
assert not is_key("statement", {"node":"Lemma"}, [], [])
assert not is_key("proof", {"node":"Key"}, ["Key"], ["Key"])
"""], cwd=draft, check=True)
            (draft / "tools/xmu.py").write_text("")
            with self.assertRaisesRegex(ValueError, "Changed tool"):
                runtime.native(draft, "ready")
