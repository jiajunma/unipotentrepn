import CombUnipotent.LeviExtension.RationalGraphEvaluate
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Transport the unit across the evaluation identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)

/-- Transport the unit across the evaluation identity. -/
theorem rational_graph_unit (hx : local_point (fun j ↦ r (k j))) (q : MvPolynomial σ ℂ)
    (hq : aeval (0 : σ → ℂ) q ≠ 0) : r (aeval k q) ≠ 0 := by
  have h_alg : r.comp (aeval k) = aeval (fun j ↦ r (k j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, aeval_X]
  have h_eval : r (aeval k q) = aeval (fun j ↦ r (k j)) q := by
    have h := congrArg (fun f : MvPolynomial σ ℂ →ₐ[ℂ] Ω ↦ f q) h_alg
    simpa only [AlgHom.comp_apply] using h
  have h_unit_source : IsUnit (aeval (fun j ↦ r (k j)) q) := hx q hq
  have h_unit : IsUnit (r (aeval k q)) := by
    rw [h_eval]
    exact h_unit_source
  exact h_unit.ne_zero

end BMSZ.Theory.LeviExtension.Effective
