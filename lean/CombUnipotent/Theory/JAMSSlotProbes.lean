import CombUnipotent.Theory.JAMSSlotMatrices

/-! # Separation on reflected test diagonals -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem slotProbe_interior {n : ℕ} {i a : Fin n} (h : i < a) (h' : a < i.rev) :
    slotProbe i a = 0 := by
  simp [slotProbe, h.ne', h'.ne]

end BMSZ.Theory.Paper.JAMS.Family
