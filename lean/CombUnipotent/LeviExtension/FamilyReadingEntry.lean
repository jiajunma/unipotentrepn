import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Nonvanishing of the mapped product forces nonvanishing of each mapped factor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)
    {ι : Type} [Fintype ι] (d : ι → R)

/-- Nonvanishing of the mapped product forces nonvanishing of each mapped factor. -/
theorem family_reading_entry (z : R →ₐ[ℂ] ℂ) (h : z (∏ i, d i) ≠ 0) :
    ∀ i : ι, z (d i) ≠ 0 := by
  rw [map_prod] at h
  exact fun i => (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))

end BMSZ.Theory.LeviExtension.Effective
