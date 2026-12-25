import CombUnipotent.CountingProof.CorrespondenceB

-- Dual partition [2] gives the empty left diagram and a one-box right diagram.
example : countPBP_B [2] = (2, 3, 1) := by decide
example : tripleSum (countPBP_B [2]) = 6 := by decide
example : tailCoeffs 1 = ((1, 2, 1), 0, 1, 1) := by decide
