import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.LeviExtension.SlicePrincipalMem

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- One nonvanishing factor forces the other factor to vanish on the smaller open. -/
theorem slice_principal_product (χ : X → A →+* ℂ) (s : A) (f : A) (g : A)
    (hfg : f * g ∈ principalEquations χ s) :
    g ∈ principalEquations χ (s * f) := by
  rw [slice_principal_mem] at hfg ⊢
  intro x hx
  have hs : χ x s ≠ 0 := by
    intro hs
    apply hx
    rw [map_mul, hs, zero_mul]
  have hf : χ x f ≠ 0 := by
    intro hf
    apply hx
    rw [map_mul, hf, mul_zero]
  have h := hfg x hs
  rw [map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hf

end BMSZ.Theory.LeviExtension.Effective
