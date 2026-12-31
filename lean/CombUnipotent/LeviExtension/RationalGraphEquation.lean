import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Equal r-values have equal z-values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)

/-- Equal r-values have equal z-values. -/
theorem rational_graph_equation (z : R →ₐ[ℂ] ℂ) (hz : ∀ a : R, r a = 0 → z a = 0) (a b : R) (h : r a = r b) : z a = z b := by
  have hsub : r (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  have hzsub : z (a - b) = 0 := hz (a - b) hsub
  rw [map_sub] at hzsub
  exact sub_eq_zero.mp hzsub

end BMSZ.Theory.LeviExtension.Effective
