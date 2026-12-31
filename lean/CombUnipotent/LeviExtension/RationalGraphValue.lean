import CombUnipotent.LeviExtension.RationalGraphEvaluate
import CombUnipotent.LeviExtension.RationalGraphEntry
import CombUnipotent.LeviExtension.RationalGraphEquation
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # The kernel equation and nonvanishing cancel the common factor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)

/-- The kernel equation and nonvanishing cancel the common factor. -/
theorem rational_graph_value (z : R →ₐ[ℂ] ℂ)
    (hz : ∀ a : R, r a = 0 → z a = 0) (p q : MvPolynomial σ ℂ) (b : R)
    (F : E → ℂ)
    (h1 : aeval (fun j ↦ r (k j)) q * r b = aeval (fun j ↦ r (k j)) p)
    (h2 : aeval (e (e.symm (fun j ↦ z (k j)))) q * F (e.symm (fun j ↦ z (k j))) =
      aeval (e (e.symm (fun j ↦ z (k j)))) p)
    (hu : z (aeval k q) ≠ 0) :
    F (e.symm (fun j ↦ z (k j))) = z b := by
  have hr : r (aeval k q * b) = r (aeval k p) := by
    rw [map_mul, rational_graph_evaluate (k := k) (r := r) (p := q), h1,
      ← rational_graph_evaluate (k := k) (r := r) (p := p)]
  have hzero : z (aeval k q * b - aeval k p) = 0 := by
    apply hz
    rw [map_sub, hr, sub_self]
  rw [map_sub, map_mul] at hzero
  rw [rational_graph_entry (e := e) (k := k) (z := z) (p := q),
    rational_graph_entry (e := e) (k := k) (z := z) (p := p)] at h2
  exact mul_left_cancel₀ hu (h2.trans (sub_eq_zero.mp hzero).symm)

end BMSZ.Theory.LeviExtension.Effective
