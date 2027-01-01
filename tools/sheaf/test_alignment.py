"""Regression checks for the corrected paper to written proof to Lean join."""
from __future__ import annotations

from copy import deepcopy
import unittest

import align
import descriptions
import graph
import implementation
import library
import passages
import proofs
import runtime
import spans
from records import read, sha


class SourceTest(unittest.TestCase):
    def test_generated_cycles_and_shortest_path(self):
        def decl(n, ty=(), val=()):
            return library.Decl(n, "CombUnipotent.Demo", "definition", False,
                                None, ty, val, "CombUnipotent.Demo")
        ds = {"a": decl("a", ("b",), ("c",)), "b": decl("b", ("a",), ("d",)),
              "c": decl("c", ("d",)), "d": decl("d", ("d",))}
        self.assertEqual(dict(implementation.walk(ds, ["a"])), {"a": 0, "b": 1, "c": 1, "d": 2})
        self.assertEqual(dict(implementation.walk(ds, ["a", "d"], 0)), {"a": 0, "d": 0})
        self.assertEqual(dict(implementation.walk(ds, ["a"], 1)), {"a": 0, "b": 1, "c": 1})
        with self.assertRaisesRegex(ValueError, "nonnegative"):
            list(implementation.walk(ds, ["a"], -1))

    def test_unicode_and_exclusive_endpoint(self):
        text = ["-- π", "  theorem α : 1 = 1 := by", "    rfl -- β"]
        command = "theorem α : 1 = 1 := by\n    rfl"
        b = spans.Binding("CombUnipotent.Demo", "M.α", "theorem", "test",
                          [2, 2, 3, 7, 2, 10, 2, 11], sha(command.encode()))
        self.assertEqual(b.extract(text), command)
        with self.assertRaisesRegex(ValueError, "Stale code"):
            b.extract([*text[:2], "    bad"])
        with self.assertRaisesRegex(ValueError, "Invalid Lean range"):
            b._replace(span=[2, 2, 3, 300, 2, 10, 2, 11]).extract(text)

    def test_selector_and_identity(self):
        d = dict(id="thm:example", declarations=["A.same", "B.same"])
        self.assertEqual(passages.select(d, "thm:example@B.same"), ["B.same"])
        self.assertEqual(passages.select(d, "thm:example"), d["declarations"])
        for invalid in ["thm:wrong", "thm:example@same", "thm:example@absent"]:
            with self.assertRaises(ValueError):
                passages.select(d, invalid)
        self.assertNotEqual(proofs.identity("A.drop?"), proofs.identity("A.drop_"))
        self.assertNotEqual(proofs.identity("α." + "B"*128), proofs.identity("β." + "B"*128))
        self.assertLessEqual(len(proofs.identity("α." + "B"*128)), 100)

    def test_renderer_is_content_addressed(self):
        # Read-only sync caches the pure rendering step, never the file contents.
        template = runtime.DEFAULT_TEMPLATE / "tools/tasks.py"
        if not template.is_file():
            self.skipTest("Native template is not installed")
        src = runtime.adapt("tools/tasks.py", template.read_bytes()).decode()
        self.assertIn('source = li.file_of(m).read_text', src)
        self.assertIn('rendered_interface(source)', src)
        compile(src, str(template), "exec")


class AlignmentTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = proofs.Catalog()
        cls.nodes = graph.load(catalog=cls.catalog)

    def test_complete_reader(self):
        c, nodes = self.catalog, self.nodes
        rep = align.check(nodes, c)
        self.assertEqual(rep["registered_declarations"], len(c.groups) - len(c.external))
        self.assertEqual(set(c.external), {"YoungDiagram", "YoungDiagram.colLen"})
        self.assertEqual(rep["numbered_with_evidence"] + len(rep["numbered_without_evidence"]),
                         len(c.paper))
        self.assertEqual(set(c.paper), {k for k in nodes if k in c.paper})
        self.assertTrue(all(nodes[i]["target"] and nodes[i]["proof"]
                            for i in c.key_records(nodes)))
        self.assertTrue(all(p["written_proof"] or p["kind"] == "definition"
                            for p in c.labels.values()))
        for i in c.key_records(nodes):
            d = nodes[i]
            self.assertEqual(d, read(graph.DAG / f"{i}.json"))
            self.assertEqual(d["proof"][0]["text"],
                             c.labels[d["bmsz"]["labels"][0]]["written_proof"])
            self.assertIn(d["lean"]["code"], graph.module_file(d["lean"]["module"]).read_text())

    def test_counting_and_descent(self):
        c, nodes = self.catalog, self.nodes
        self.assertEqual({n.rsplit(".", 1)[-1] for n in c.papers["C-10.2"]},
                         {"toSpecial", "toSpecial_signature", "familyEquiv", "fixedEquiv",
                          "prop_10_2", "prop_10_2_sum"})
        self.assertTrue(all(nodes[f"C-10.{i}"]["formal"]["level"] == "complete"
                            for i in range(1, 16)))
        self.assertTrue(all(nodes[f"A-11.{i}"]["formal"]["level"] == "complete"
                            for i in range(1, 23)))
        self.assertIn("CountingSelectionCount", graph.closure(nodes, ["CountingProposition102"]))
        self.assertIn("JAMSIntervalD", graph.closure(nodes, ["JAMSProposition315"]))
        self.assertIn("JAMSOrthogonalInverse", graph.closure(nodes, ["A-3.15"]))
        self.assertIn("JAMSGeometric410", graph.closure(nodes, ["JAMSProposition410"]))
        self.assertIn("JAMSUnitaryDeletion", graph.closure(nodes, ["A-12.3"]))
        self.assertIn("BMSZ.Orbit.SYD.descend?", c.bindings)
        self.assertIn("BMSZ.TypeA.Tower.lift?", c.bindings)

    def test_howe(self):
        nodes = self.nodes
        relation = nodes["HoweCorrespondence"]
        self.assertIn("HoweAlgebraicDuality", relation["formal"]["nodes"])
        self.assertTrue(any(nodes[i]["lean"]["declaration"].endswith(".joint_equiv")
                            for i in relation["formal"]["nodes"]))
        self.assertIn("HowePositiveQuotient", graph.endpoints(nodes, "HoweSimpleHead"))
        self.assertIn("SourceOccurs", nodes["HoweSourceGraph"]["lean"]["statement"])
        self.assertIn("Nontrivial", nodes["HowePositiveQuotient"]["lean"]["statement"])
        self.assertNotEqual(nodes["HoweRealDuality"]["lean"]["module"],
                            nodes["HowePolynomialDuality"]["lean"]["module"])
        self.assertEqual(align.resolve(nodes, self.catalog, ["DualPart.prop_10_2",
                                "thm:all_pairs@prop_10_2"]), ["CountingSelectionCount"])

    def test_shared_statements(self):
        nodes = self.nodes
        for key, owner in (("C-4.11", "CountingLemma411"), ("C-3.26", "CountingProposition326"),
                           ("A-9.5", "JAMSProposition95")):
            d = nodes[key]
            self.assertEqual(d["argument"]["owner"], owner)
            self.assertEqual(graph.written_body(d), graph.written_body(nodes[owner]))
            self.assertEqual(graph.endpoints(nodes, key), [key])
            self.assertEqual(graph.native_ids(nodes, key), [owner])
            self.assertTrue(d["target"])
            self.assertTrue(d["proof"])
            self.assertEqual(d["formal"]["level"], "component")
        projected, sources = graph.project(nodes, ["A-9.5", "JAMSProposition95", "C-4.11"])
        self.assertEqual({k for k, d in projected.items() if d["target"]},
                         {"JAMSProposition95", "CountingLemma411"})
        self.assertNotIn("A-9.5", projected)
        self.assertIn("sheaf/dag/arguments.tsv", sources)
        self.assertIn("lean/blueprint/papers/entries.tsv", sources)
        self.assertIn("lean/blueprint/papers/routes/A-9.md", sources)

    def test_argument_requires_comparison(self):
        key = "C-4.11"
        row = proofs.arguments()[key]
        name = row["node"]
        owner = deepcopy(self.nodes[name])
        owner.pop("formal")
        paper = self.catalog.paper
        for field in ("statement", "stmt_deps", "scope", "hypotheses"):
            d = deepcopy(owner)
            target = d if field in d else d["bmsz"]
            target[field] += ["Extra"] if isinstance(target[field], list) else " changed"
            with self.assertRaisesRegex(ValueError, "Review the statement"):
                proofs.connect_arguments({name: d}, paper, {key: row})
        for bad in (dict(row, review=""), dict(row, node="Unknown")):
            with self.assertRaises(ValueError):
                proofs.connect_arguments({name: owner}, paper, {key: bad})
        local = {name: owner}
        proofs.connect_arguments(local, paper, {key: row})
        local[key]["proof"][0]["text"] += " changed"
        self.assertNotEqual(local[key]["proof"], local[name]["proof"])
        with self.assertRaisesRegex(ValueError, "exact written argument"):
            graph.validate(local)

    def test_incomplete_applications(self):
        for i in ("A-2.1", "A-2.4", "C-2.27", "CountingTheorem227",
                  "C-2.22", "CountingRemark222", "HoweProductGraph", "HoweTensorContractions"):
            d = self.nodes[i]
            self.assertEqual(d["formal"]["level"], "component")
            self.assertEqual(graph.endpoints(self.nodes, i), [i])
        self.assertNotIn("formal", self.nodes["A-2.2"])

    def test_cannot_turn_a_reference_into_a_binding(self):
        d = deepcopy(self.nodes["C-10.2"])
        d["formal"]["nodes"] = ["C-10.2"]
        with self.assertRaisesRegex(ValueError, "unproved"):
            graph.validate({d["id"]: d})
        d["formal"]["level"] = "reference"
        with self.assertRaisesRegex(ValueError, "complete"):
            graph.check_node(d, graph.pin())
        d = deepcopy(self.nodes["HoweRealDuality"])
        d["lean"]["code"] = "another declaration"
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            graph.check_node(d, graph.pin())

    def test_statement_selection(self):
        from types import SimpleNamespace

        decl = SimpleNamespace(kind="theorem", projection=False)
        current = {"a": decl, "b": decl, "c": decl, "d": decl,
                   "p": SimpleNamespace(kind="theorem", projection=True),
                   "f": SimpleNamespace(kind="definition", projection=False)}
        commands = current.keys() - {"d"}
        self.assertEqual(descriptions.eligible(commands, {"b"}, current), {"a", "c"})
        self.assertEqual(descriptions.coverage(commands, {"b"}, {"c": {}}, current),
                         {"eligible": 2, "missing": 1, "first_missing": ["a"]})

    def test_supplementary_statements(self):
        c = self.catalog
        self.assertTrue(c.notes)
        self.assertFalse(c.groups.keys() & c.notes.keys())
        self.assertTrue({"MYD", "CountingProof", "Howe"} <=
                        {c.commands[n].module.split(".")[1] for n in c.notes})
        for n, row in c.notes.items():
            d = self.nodes[c.ids[n]]
            self.assertEqual(d["statement"], row["statement"])
            self.assertEqual(d["bmsz"]["description"]["formula"], row["formula"])
            self.assertNotIn("proof", d)
            self.assertNotIn("formal", d)
            self.assertEqual(d["lean"]["declaration"], n)
            self.assertEqual(d["bmsz"].get("evidence"), c.commands[n].batch)
            self.assertEqual(align.resolve(self.nodes, c, [n]), [c.ids[n]])

    def test_readable_statement_and_proof(self):
        c = self.catalog
        n = "AC.base_nonzero"
        i = c.ids[n]
        result = align.readable(i, self.nodes[i], code=True)
        self.assertIn(c.notes[n]["statement"], result)
        self.assertIn(c.notes[n]["formula"], result)
        self.assertIn(self.nodes[i]["lean"]["code"], result)
        self.assertIn("\n\n### Lean proposition\n\n~~~lean\n", result)
        self.assertIn("No separate written proof", result)
        self.assertNotIn("### Written proof", result)
        k = "HoweRealDuality"
        self.assertIn("### Written proof", align.readable(k, self.nodes[k]))
        self.assertIn("component", align.readable("C-2.22", self.nodes["C-2.22"]))

    def test_statement_visibility(self):
        self.assertEqual(descriptions.visibility("u", "protected theorem u : True"), "public")
        self.assertEqual(descriptions.visibility("_private.D.0.u", "lemma u : True"), "private")
        self.assertEqual(descriptions.visibility("u", "local instance u : P"), "instance")
        self.assertEqual(descriptions.visibility("u", "structure X where"), "generated")

    def test_header_comparison(self):
        c = self.catalog
        n = next(iter(c.notes))
        r, b = c.notes[n], c.commands[n]
        import json
        from pathlib import Path
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as tmp:
            p = Path(tmp) / "types.jsonl"
            one = json.dumps([b.module, n, {"formula": r["formula"]}, None]) + "\n"
            p.write_text(one)
            self.assertEqual(descriptions.compare_types({n: r}, c.commands, p), 1)
            with self.assertRaisesRegex(ValueError, "Changed Lean proposition"):
                descriptions.compare_types({n: dict(r, formula="False")}, c.commands, p)
            p.write_text(one + one)
            with self.assertRaisesRegex(ValueError, "duplicate header"):
                descriptions.compare_types({n: r}, c.commands, p)
            p.write_text("")
            with self.assertRaisesRegex(ValueError, "Missing"):
                descriptions.compare_types({n: r}, c.commands, p)

    def test_protect_private_statements(self):
        c = self.catalog
        n = next(n for n in c.notes if n.startswith("_private."))
        i = c.ids[n]
        d = deepcopy(self.nodes[i])
        self.assertEqual(d["bmsz"]["mode"], "source")
        with self.assertRaisesRegex(ValueError, "not a project theorem"):
            graph.project({i: d}, [i])
        d["bmsz"]["mode"] = "reuse"
        with self.assertRaisesRegex(ValueError, "visibility"):
            graph.check_node(d, graph.pin())
        r = dict(c.notes[n])
        r.pop("source")
        b = c.commands[n]
        family = b.module.split(".")[1]
        with self.assertRaisesRegex(ValueError, "Stale"):
            descriptions.validate(r, b._replace(digest=sha(b"other")), family)
        with self.assertRaisesRegex(ValueError, "Unexpected owner"):
            descriptions.validate(r, b, "Missing")
        with self.assertRaisesRegex(ValueError, "independent review"):
            descriptions.validate(dict(r, review=r["translation"]), b, family)
        with self.assertRaisesRegex(ValueError, "Invalid translation"):
            descriptions.validate(dict(r, translation=dict(r["translation"], attempt=5)), b, family)

    def test_actual_lean_dependencies(self):
        queries = ["CountingSelectionCount", "thm:all_pairs@prop_10_2", "HoweRealDuality"]
        rows = list(align.trace(self.nodes, self.catalog, queries, limit=1, code=True))
        selected = {d["node"]: d for d in rows if d["depth"] == 0}
        self.assertEqual(set(selected), {"CountingSelectionCount", "HoweRealDuality"})
        self.assertEqual(selected["CountingSelectionCount"]["selected_by"], queries[:2])
        names = {d["declaration"] for d in rows}
        self.assertEqual(len(names), len(rows))
        for k, r in selected.items():
            self.assertEqual(r["code"], self.nodes[k]["lean"]["code"])
            self.assertTrue(r["value_refs"])
            self.assertTrue(set(r["type_refs"] + r["value_refs"]) <= names)

    def test_projection(self):
        projected, files = graph.project(self.nodes, ["C-10.2", "HoweCorrespondence"])
        self.assertIn("HoweAlgebraicDuality", projected)
        self.assertIn("CountingSelectionSum", projected)
        self.assertTrue(all(d["bmsz"]["mode"] in {"reuse", "mathlib"} for d in projected.values()))
        self.assertNotIn("HoweCorrespondence", projected)
        self.assertIn("lean/CombUnipotent/CountingProof/Independence.lean", files)
        self.assertIn("lean/blueprint/src/chapters/written_polyhowe.tex", files)
        self.assertIn("proof", self.nodes["HoweCorrespondence"])
        self.assertEqual(self.nodes["HoweCorrespondence"]["bmsz"]["mode"], "split")


if __name__ == "__main__":
    unittest.main()
