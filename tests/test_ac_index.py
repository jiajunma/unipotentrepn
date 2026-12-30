"""Documentation checks for the proof index. No Lean status is inferred."""

import unittest

from tools.ac_index import load, needs, order, select


class ProofIndex(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = load()

    def query(self, *keys, mode="all"):
        return [row["step"] for row in select(self.index, keys, mode)]

    def test_index_and_order(self):
        earlier = set()
        for step, row in self.index.items():
            self.assertTrue(set(needs(row)) <= earlier, step)
            earlier.add(step)

    def test_cycle_and_missing_step(self):
        with self.assertRaisesRegex(ValueError, "A1 -> A2 -> A1"):
            order({"A1": {"needs": "A2"}, "A2": {"needs": "A1"}})
        with self.assertRaisesRegex(ValueError, "Unknown prerequisite A2"):
            order({"A1": {"needs": "A2"}})
        with self.assertRaisesRegex(ValueError, "No step"):
            self.query("absent")

    def test_lookup(self):
        self.assertIn("Y7", self.query("415", mode="only"))
        self.assertIn("I5p", self.query("A-9.5", mode="only"))
        self.assertIn("LA6", self.query("C-2.20", mode="only"))
        self.assertIn("E6", self.query("Y3", mode="uses"))
        self.assertNotIn("Y3", self.query("E6", mode="uses"))
        self.assertEqual(set(self.query("E6", mode="direct")), {"E5", "T5", "T7", "E6"})

    def test_short_routes(self):
        for goal, expected, excluded in (
            ("B7z", ("P1", "B6"), ("P5", "P7")),
            ("CF3", ("CF1", "CF2"), ("C3", "C4", "C5", "S1", "B4")),
            ("C6", ("CF3r", "C4"), ("CF4", "C5m", "S3")),
            ("C7", ("C6", "CF4", "S4"), ("G2", "Y1", "P7")),
            ("Y7f", ("C7", "I2"), ("P7", "G2", "Y3")),
            ("Y7w", ("Y3", "C7"), ("P7", "R4", "I3")),
            ("HF4", ("PJ1b", "HF1", "HF2", "HF3"), ("PS1", "PS3", "C7", "G2", "P7")),
            ("HF6", ("HF4", "HF5"), ("PS1", "PS3", "G5", "I3", "PJ3")),
            ("I5p", ("Y7w", "PJ6b", "PJ4e", "HF4"),
             ("P7", "PS1", "PS3", "G2", "G5", "PJ5", "I3", "R4", "HF5")),
            ("I5r", ("Y7w", "P7"), ("PJ4", "G2", "G5", "D4", "I3", "R4")),
            ("PJ6", ("PJ5", "P7", "PS3"), ("Y7w", "C7")),
            ("PB2", ("SR5", "I3", "HF6", "L5"), ("W2", "P7", "PJ3", "PS3", "PJ4", "C7")),
            ("PB3", ("A4d", "PJ3"), ("A5", "A4", "V3", "C7", "W2")),
            ("AM1", ("AH5w", "AQ3"), ("X1", "X3", "V4", "P7", "A4d", "PJ1")),
            ("AM4", ("AM2", "AM3", "A4d", "N3", "P6"), ("P7", "PS3", "A4", "C7")),
            ("AH2a", ("AH2", "A4"), ("AM4",)),
            ("AI3a", ("AI3", "A4"), ("AM4",)),
            ("AS7", ("AM4", "AD8", "AQ7"), ("P7", "A4", "PB3", "PS3")),
            ("K2e", ("K1", "K2t"), ("K2", "K3", "P7", "V6")),
            ("K4g", ("K4p", "K4o", "P1"), ("K2l", "K4h", "P7", "V6")),
            ("K4c", ("K2l", "K4g", "J6g"), ("J1b", "K4h", "P7", "V6")),
            ("K4", ("K4c", "J1b", "P7"), ("V6", "E6")),
            ("IT4", ("IT2", "V6", "J1"), ("P5", "P6", "P7", "O5", "SR5")),
            ("K4d", ("K4c", "IT3", "J1"), ("P7", "V6", "E6")),
            ("E6", ("I5p", "J6", "IT3", "E3", "T6"),
             ("P7", "P6", "K4", "K4c", "K4g", "N2", "M4")),
            ("W2", ("O6a", "K4"), ("V6", "E6", "W6")),
            ("RC5", ("RG3", "RG4", "RC2", "MR4", "UD4t"),
             ("UR1", "OQ1", "OQ4", "X7", "UD4", "P7", "AS6")),
            ("FT4m", ("F2", "FT2", "FT3"), ("AI6", "AS6", "P7", "C7")),
            ("FT4", ("FT4m", "AI6"), ("F6", "AS6", "P7")),
            ("RO3", ("AM1", "OQ2c", "X7c", "UR5", "A4d"),
             ("P7", "PB3", "OQ1", "K4", "X7", "UR1", "C7", "AS6")),
            ("RW4", ("RW1", "RW2", "RW3"), ("RO6", "AM1", "FT1")),
            ("RL1", ("RG3", "MR4", "RO5", "RW4", "FT4m", "UR5", "AM4"),
             ("P7", "PB3", "OQ1", "OC1", "K4", "X7", "AS6")),
            ("RL3", ("RL1", "AS6", "LR2", "LR3"), ("P7", "X7")),
            ("FL5", ("FL3i", "PB2", "N2", "HF6", "PS3", "FL4f"),
             ("FL4", "PB3", "P7", "C7", "AS6")),
            ("FL5c", ("FL5", "FL4"), ("PB3", "OC1", "P7")),
            ("FL5a", ("FL3i", "AM4", "PB3"), ("PB2", "P7", "C7")),
            ("FO3", ("FO2", "Z4c", "PB1"), ("P7", "FL5", "FO4")),
            ("FC3", ("FC1", "PB2", "LA2", "P7i"), ("P7", "FS1")),
            ("FS2", ("FS1", "FO5", "FL5", "FC3", "FL1r"),
             ("P7", "PC6", "AS6", "FL4", "RO3", "RL1", "F6")),
            ("FS3m", ("FS2", "AS6", "PC6", "LA7", "F6"), ("RL1",)),
            ("PH3", ("PH1", "PH2", "N1", "FO3"), ("FL5", "P7", "PB2")),
            ("FR1", ("FL2", "N1", "P6"), ("P7", "FL4", "PB3")),
            ("FR4t", ("FR1a", "FR2", "FR3", "PH3", "FL4f", "FL5"),
             ("P7", "AS6", "FS2", "RL1", "FL4")),
            ("FW1", ("Z4c", "PB1", "FO2"), ("FL5", "P7", "PB2", "PH3")),
            ("FK4", ("FW3", "FK2", "FK3", "FR4g", "FR2", "FL3", "FL4", "N3"),
             ("P7", "FL5", "PH3", "AS6", "PC6", "FS1", "RL1")),
            ("AD8", ("AI5", "AD7"), ("AQ6", "AS6")),
            ("UR6", ("A4d", "UR2", "UR5"), ("PS3", "PB3", "A6", "X7")),
            ("UE4", ("UD5", "UE2", "UR6"), ("AQ5", "AI6", "AD8", "AH6", "AS3")),
            ("LR1", ("RT4a", "A6"), ("AQ6", "X7", "AD8", "AS6")),
            ("UB3p", ("UE4", "LR2p", "UB2", "AH6"), ("AQ7", "AD8", "AS3")),
            ("UB3", ("AS6", "AD8", "UB3p", "LR3", "UJ3p"), ("AQ7", "AS7", "P7", "A4", "PB3", "PS3")),
            ("OD1", ("GC5", "SC3"), ("GR5", "PC6")),
            ("SR5", ("O5", "K1", "K3", "L5g", "OC2i"),
             ("V3", "C7", "P7", "E6", "K4", "OC1", "OC3", "W2", "W6")),
            ("PC6", ("PC3", "GD2", "GR5", "SR5"),
             ("P5", "P7", "AS7", "K4", "OC4", "W6", "W2", "OQ1w")),
        ):
            with self.subTest(goal=goal):
                actual = set(self.query(goal))
                self.assertTrue(set(expected) <= actual, set(expected) - actual)
                self.assertFalse(set(excluded) & actual, set(excluded) & actual)


if __name__ == "__main__":
    unittest.main()
