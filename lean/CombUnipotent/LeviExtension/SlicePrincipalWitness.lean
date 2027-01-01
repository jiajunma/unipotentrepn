import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.LeviExtension.SlicePrincipalPoint

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- A smaller nonempty principal open from a nonequation. -/
theorem slice_principal_witness (χ : X → A →+* ℂ) (s : A) (f : A)
    (hf : f ∉ principalEquations χ s) :
    ∃ x : X, χ x (s * f) ≠ 0 := by
  obtain ⟨x, hx, hy⟩ := slice_principal_point χ s f hf
  refine ⟨x, ?_⟩
  rw [map_mul]
  exact mul_ne_zero hx hy

end BMSZ.Theory.LeviExtension.Effective
