"""Small isolated SHEAF contract examples."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import graph
from records import DATA, lines, read, safe_child


def seed(name="Goal"):
    return dict(id=name, kind="statement", source="Example, first claim",
                statement="The identity map fixes every point.",
                stmt_deps=[], proof_deps=[], bmsz=dict(mode="seed",
                    scope="Any type.", sources=["AGENTS.md"], corrections=[],
                    hypotheses=[], issue=815))


def split(name="Goal", deps=("First",)):
    d = seed(name)
    d["bmsz"]["mode"] = "split"
    d.update(proof_origin="Example", proof_deps=list(deps),
             proof=[dict(text="Apply the defining equality.", uses=list(deps),
                         elementary=not deps)],
             mathlib_searches=dict(revision=graph.pin(), date="2026-12-30",
                                   tool="fixture", result=[dict(query="identity", count=1)]))
    return d


class GraphTest(unittest.TestCase):
    def test_review_boundary(self):
        item = next(lines(DATA / "migration/imported.jsonl"))
        with self.assertRaisesRegex(ValueError, "Unknown"):
            graph.check_node(item, graph.pin())
        item = seed()
        item["status"] = "exact"
        with self.assertRaises(ValueError):
            graph.check_node(item, graph.pin())
        item = seed()
        item["bmsz"]["issue"] = 40
        with self.assertRaises(ValueError):
            graph.check_node(item, graph.pin())

    def test_project(self):
        nodes = dict(Goal=split(), First=split("First", ()), Other=seed("Other"))
        nodes["Goal"]["stmt_deps"] = ["Common"]
        nodes["Common"] = seed("Common")
        self.assertEqual(graph.closure(nodes, ["Goal"], True), ["Common", "Goal"])
        projected, hashes = graph.project(nodes, ["Goal"])
        self.assertEqual(set(projected), {"Goal", "First", "Common"})
        self.assertEqual(list(hashes), ["AGENTS.md"])
        self.assertTrue(projected["Goal"]["target"])
        self.assertNotIn("target", nodes["Goal"])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "nodes"
            graph.write_dag(path, projected)
            self.assertEqual(read(path / "First.json"), projected["First"])
            with self.assertRaises(ValueError):
                graph.write_dag(path, projected)

    def test_argument_scheduling(self):
        owner = split("Owner", ())
        a = dict(owner="Owner", review="Same objects and hypotheses.", sources=["AGENTS.md"])
        alias = dict(owner, id="Number", argument=a)
        top = split("Top", ["Number", "Owner"])
        nodes = {"Owner": owner, "Number": alias, "Top": top}
        p, _ = graph.project(nodes, ["Top", "Number"])
        self.assertEqual(set(p), {"Top", "Owner"})
        self.assertEqual(p["Top"]["proof_deps"], ["Owner"])
        self.assertEqual(p["Top"]["proof"][0]["uses"], ["Owner"])
        self.assertNotIn("argument", p["Owner"])
        for change in (dict(statement="Something else"), dict(argument=dict(a, owner="Unknown")),
                       dict(argument=dict(a, owner="Number")), dict(argument=dict(a, review=""))):
            with self.assertRaises(ValueError):
                graph.validate(dict(nodes, Number=dict(alias, **change)))

    def test_missing_or_cyclic(self):
        with self.assertRaisesRegex(ValueError, "Missing"):
            graph.validate(dict(Goal=split()))
        with self.assertRaisesRegex(ValueError, "Cycle"):
            graph.validate(dict(Goal=split(), First=split("First", ["Goal"])))
        with self.assertRaises(ValueError):
            graph.validate(dict(Wrong=seed()))

    def test_proof(self):
        for patch in [dict(uses=[]), dict(text=" "), dict(elementary=True),
                      dict(uses=["Another"]), dict(uses=["First", "First"])]:
            node = split()
            node["proof"][0].update(patch)
            with self.assertRaises(ValueError):
                graph.check_node(node, graph.pin())
        for key in ("proof", "proof_origin", "mathlib_searches"):
            node = split()
            del node[key]
            with self.assertRaises(ValueError):
                graph.check_node(node, graph.pin())

    def test_mathlib(self):
        d = split(deps=())
        d["bmsz"]["mode"] = "mathlib"
        d.pop("proof")
        d["mathlib_match"] = dict(declaration="id_eq", comparison="Example")
        graph.validate(dict(Goal=d))
        with self.assertRaises(ValueError):
            graph.project(dict(Goal=d), ["Goal"])
        with self.assertRaises(ValueError):
            graph.validate(dict(Goal=d), "another pin")
        d["mathlib_match"].pop("comparison")
        with self.assertRaises(ValueError):
            graph.validate(dict(Goal=d))

    def test_reuse(self):
        d = seed()
        d["bmsz"].update(mode="reuse", review="Exact scope checked", evidence="Example")
        d["lean"] = dict(module="CombUnipotent.Algebra.A", declaration="A.a",
                         statement="theorem a : True")
        graph.validate(dict(Goal=d))
        e = deepcopy(d)
        e["id"] = "Other"
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            graph.validate(dict(Goal=d, Other=e))
        with self.assertRaisesRegex(ValueError, "Missing source"):
            graph.project(dict(Goal=d), ["Goal"])

    def test_paths(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path / "link").symlink_to(path)
            for rel in ("link/file", "../file", "/file", ""):
                with self.assertRaises(ValueError):
                    safe_child(path, rel)
            for name in ("../Bad", "Mathlib.Logic", "CombUnipotent..A", "CombUnipotent.A/../../"):
                with self.assertRaises(ValueError):
                    graph.module_file(name, path)
