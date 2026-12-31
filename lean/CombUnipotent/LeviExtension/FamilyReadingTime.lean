import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Cancelling the linear equivalence reduces the claim to hz -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)
    {ι : Type} [Fintype ι] (d : ι → R)

/-- Cancelling the linear equivalence reduces the claim to hz. -/
theorem family_reading_time (t : σ) (z : R →ₐ[ℂ] ℂ) (hz : z (k t) ≠ 0) :
    e (e.symm (fun j ↦ z (k j))) t ≠ 0 := by
  rw [e.apply_symm_apply]
  exact hz

end BMSZ.Theory.LeviExtension.Effective
