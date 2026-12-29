import CombUnipotent.Theory.JAMSFixedOrder
import CombUnipotent.Theory.JAMSFixedSup

/-! # The greatest ideal over the restricted character on the full matrix group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory

theorem fixed_greatest {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) :
    ∃ M, IsGreatest {I | OverFixed χ I} M := by
  apply fixed_union χ (fixed_nonempty χ)
  intro I J hi hj
  exact stable_sup χ hi hj (fixed_sup_proper χ hi hj)

end BMSZ.Theory.Paper.JAMS.Family
