import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Unitary.Infinitesimal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! # Squared lengths of the doubled strings and their strict merge inequality -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.NeutralSquare
open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Orbit

theorem row_merge_difference (a b : ℤ) :
    (a + b) ^ 3 - (a + b) - ((a ^ 3 - a) + (b ^ 3 - b)) = 3 * a * b * (a + b) := by
  ring

end BMSZ.Theory.Paper.JAMS.NeutralSquare
