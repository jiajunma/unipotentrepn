import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.LeviExtension.SlicePrincipalMem

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- An open with a point has a proper vanishing ideal. -/
theorem slice_principal_proper (χ : X → A →+* ℂ) (s : A) (h : ∃ x : X, χ x s ≠ 0) : principalEquations χ s ≠ ⊤ := by
  obtain ⟨x, hx⟩ := h
  intro htop
  have h1 : (1 : A) ∈ principalEquations χ s := by
    rw [htop]
    simp
  have hz : χ x 1 = 0 := (slice_principal_mem χ s (1 : A)).mp h1 x hx
  exact one_ne_zero ((χ x).map_one.symm.trans hz)

end BMSZ.Theory.LeviExtension.Effective
