import unittest
from collections import Counter

import inputs


class InputTest(unittest.TestCase):
    def test_inventory(self):
        rows = inputs.register()
        inputs.check_domains(rows, inputs.DOMAIN.read_text(encoding="utf-8"))
        self.assertEqual(Counter(row["disposition"] for row in rows.values()),
                         {"conditional": 44, "specialized": 2, "unused": 3})
        self.assertEqual(rows["rallis"]["issues"], [513, 547])
        self.assertEqual(rows["duflo"]["issues"], [574])
        self.assertEqual(rows["characterIndependent"]["disposition"], "conditional")

    def test_missing_domain(self):
        rows = inputs.register()
        del rows["clifford"]
        with self.assertRaisesRegex(ValueError, "domain map"):
            inputs.check_domains(rows, inputs.DOMAIN.read_text(encoding="utf-8"))

    def test_wrong_proposition_for_a_known_domain(self):
        rows = inputs.register()
        a, b = rows["clifford"], rows["primitive"]
        a["names"], b["names"] = b["names"], a["names"]
        with self.assertRaisesRegex(ValueError, "domain map"):
            inputs.check_domains(rows, inputs.DOMAIN.read_text(encoding="utf-8"))

    def test_no_reused_target_for_distinct_inputs(self):
        name = {"disposition": "specialized", "names": ["Comparison"]}
        with self.assertRaisesRegex(ValueError, "mapped input"):
            inputs.check_library({"a": name, "b": name}, [])

    def test_legacy_references_and_missing_targets(self):
        index = {"a": {"disposition": "conditional", "names": ["A"]}}
        item = dict(name="A", kind="definition", type=[], value=[])
        inputs.check_library(index, [item])
        with self.assertRaisesRegex(ValueError, "Missing"):
            inputs.check_library(index, [])
        with self.assertRaisesRegex(ValueError, "kind"):
            inputs.check_library(index, [dict(item, kind="theorem")])
        for part in ("name", "type", "value"):
            for n in (inputs.RETIRED, inputs.RETIRED + ".mk"):
                x = dict(item)
                x[part] = n if part == "name" else [n]
                with self.assertRaisesRegex(ValueError, "Retired"):
                    inputs.check_library(index, [item, x])
