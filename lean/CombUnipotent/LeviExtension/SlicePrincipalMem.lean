import CombUnipotent.LeviExtension.SlicePrincipal

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- Membership in the equations on a principal open. -/
theorem slice_principal_mem (χ : X → A →+* ℂ) (s : A) (f : A) :
    f ∈ principalEquations χ s ↔ ∀ x : X, χ x s ≠ 0 → χ x f = 0 := by
  simp only [principalEquations, Submodule.mem_iInf, RingHom.mem_ker]

end BMSZ.Theory.LeviExtension.Effective
