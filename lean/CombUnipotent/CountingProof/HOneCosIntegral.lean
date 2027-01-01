import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Evaluate the integral regular action. -/
theorem coset_integral_apply (h k : H) (v : H → ℂ) (x : H) : doubleAction H (h,k) v x = v (h⁻¹ * x * k) := by
  rw [doubleAction_apply]
  rfl

end BMSZ.Counting.Hecke
