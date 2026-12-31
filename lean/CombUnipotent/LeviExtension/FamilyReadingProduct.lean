import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # The image of a finite product of nonzero images is nonzero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)
    {ι : Type} [Fintype ι] (d : ι → R)

/-- The image of a finite product of nonzero images is nonzero. -/
theorem family_reading_product (hd : ∀ i, r (d i) ≠ 0) : r (∏ i, d i) ≠ 0 := by
  classical
  rw [map_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact hd i

end BMSZ.Theory.LeviExtension.Effective
