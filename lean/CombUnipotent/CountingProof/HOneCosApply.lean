import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Evaluate the restricted regular action. -/
theorem ambientAction_apply (φ : H →* G) (g : G) (h : H) (v : G → ℂ) (x : G) :
    ambientAction φ (g,h) v x = v (g⁻¹ * x * φ h) := by
  change doubleAction G (g, φ h) v x = v (g⁻¹ * x * φ h)
  rw [doubleAction_apply]
  rfl

end BMSZ.Counting.Hecke
