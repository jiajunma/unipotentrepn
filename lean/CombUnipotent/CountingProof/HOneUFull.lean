import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneWAct
import CombUnipotent.Specht.StripAverage
import CombUnipotent.JInduction.Central
import CombUnipotent.CountingProof.HOneFMean
import CombUnipotent.CountingProof.HOneQRight
import CombUnipotent.CountingProof.HOneQFormula
import CombUnipotent.CountingProof.HOneUMean
import CombUnipotent.CountingProof.HOneUSame
import CombUnipotent.CountingProof.HOneUTotal
import CombUnipotent.CountingProof.HeckeRightSupport

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {W V : Type} [Group W] [AddCommGroup V] [Module ℂ V]

/-- On the supporting double cell the multiplicity is the full dimension. -/
theorem cellMultiplicity_full [Fintype W] [FiniteDimensional ℂ V] (d : Basis W ℂ (W → ℂ)) (X : Representation ℂ W V) [X.IsIrreducible] (i : W) (hi : regularDiagonal d X i ≠ 0) (o : W) (ho : o ∈ regularCell d i) : cellMultiplicity d o X = finrank ℂ V := by
  apply Nat.cast_injective (R := ℂ)
  rw [cellMultiplicity_diagonal]
  simp_rw [regularDiagonal_same d X i hi o ho]
  rw [regularDiagonal_total, ← mul_assoc,
    inv_mul_cancel₀ (OAI.Saxl.complex_card_ne_zero W), one_mul]
  exact Representation.char_one X

end BMSZ.Counting.Hecke
