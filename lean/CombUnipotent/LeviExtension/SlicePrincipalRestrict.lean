import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.LeviExtension.SlicePrincipalMem

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- Restriction to a smaller principal open preserves all equations. -/
theorem slice_principal_restrict (χ : X → A →+* ℂ) (s : A) (f : A) :
    principalEquations χ s ≤ principalEquations χ (s * f) := by
  intro g hg
  apply (slice_principal_mem χ (s * f) g).mpr
  intro x hx
  have hs : χ x s ≠ 0 := by
    intro hs
    apply hx
    rw [map_mul, hs, zero_mul]
  exact (slice_principal_mem χ s g).mp hg x hs

end BMSZ.Theory.LeviExtension.Effective
