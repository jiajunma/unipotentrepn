import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- A real orthonormal frame gives identity at the base point. -/
theorem adjointFrameCurve_at_zero [DecidableEq κ] [DecidableEq ι]
    (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (h0 : F 0 = 1) (h1 : J 0 = 1)
    (N : ι → Matrix κ κ ℂ)
    (hN : ∀ i j : ι, realFrameEntry (N i) (N j) = if i = j then 1 else 0) :
    adjointFrameCurve N F J 0 = 1 := by
  ext i j
  simp only [adjointFrameCurve, Matrix.of_apply, h0, h1, one_mul, mul_one, hN, Matrix.one_apply]

end BMSZ.Theory.LeviExtension
