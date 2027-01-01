import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.LeviExtension.SlicePrincipalMem

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- A function outside the equations is nonzero at a point of the open. -/
theorem slice_principal_point (χ : X → A →+* ℂ) (s : A) (f : A) (hf : f ∉ principalEquations χ s) : ∃ x : X, χ x s ≠ 0 ∧ χ x f ≠ 0 := by
  by_contra h
  apply hf
  rw [slice_principal_mem]
  intro x hxs
  by_contra hxf
  exact h ⟨x, hxs, hxf⟩

end BMSZ.Theory.LeviExtension.Effective
