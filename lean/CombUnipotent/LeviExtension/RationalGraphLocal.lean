import CombUnipotent.LeviExtension.RationalGraphUnit
import CombUnipotent.LeviExtension.RationalGraphEntry
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Choose the pulled-back principal-open denominator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)

/-- Choose the pulled-back principal-open denominator. -/
theorem rational_graph_local (hx : local_point (fun j ↦ r (k j))) (P : E → Prop) (hP : near_zero e P) :
    ∃ d : R, r d ≠ 0 ∧ ∀ z : R →ₐ[ℂ] ℂ, z d ≠ 0 → P (e.symm (fun j ↦ z (k j))) := by
  unfold near_zero at hP
  obtain ⟨q, hq0, hq⟩ := hP
  refine ⟨aeval k q, rational_graph_unit (k := k) (r := r) hx q hq0, ?_⟩
  intro z hzd
  refine hq _ ?_
  have h := rational_graph_entry (e := e) (k := k) z q
  rw [h]
  exact hzd

end BMSZ.Theory.LeviExtension.Effective
