import CombUnipotent.LeviExtension.RationalGraphLocal
import CombUnipotent.LeviExtension.RationalGraphUnit
import CombUnipotent.LeviExtension.RationalGraphValue
import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # A product open forces both the local equation and denominator nonvanishing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPolynomial
open scoped TensorProduct

variable {E σ R Ω : Type} [AddCommGroup E] [Module ℂ E] [CommRing R] [Algebra ℂ R]
    [Field Ω] [Algebra ℂ Ω] (e : E ≃ₗ[ℂ] (σ → ℂ))
    (k : σ → R) (r : R →ₐ[ℂ] Ω)

/-- A product open forces both the local equation and denominator nonvanishing. -/
theorem rational_graph_open (hx : local_point (fun j ↦ r (k j))) (F : E → ℂ) (b : R) (hrv : rational_value e (fun j ↦ r (k j)) F (r b)) : ∃ d : R, r d ≠ 0 ∧ ∀ z : R →ₐ[ℂ] ℂ, (∀ a : R, r a = 0 → z a = 0) → z d ≠ 0 → F (e.symm (fun j ↦ z (k j))) = z b := by
  rcases hrv with ⟨p, q, hq0, hnear, hrel⟩
  rcases hnear with ⟨t, ht0, hlocal⟩
  have hr_t : r (aeval k t) ≠ 0 :=
    rational_graph_unit (k := k) (r := r) hx t ht0
  have hr_q : r (aeval k q) ≠ 0 :=
    rational_graph_unit (k := k) (r := r) hx q hq0
  refine ⟨aeval k t * aeval k q, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hr_t hr_q
  · intro z hz hzd
    have hzd' : z (aeval k t) * z (aeval k q) ≠ 0 := by
      simpa only [map_mul] using hzd
    have hzt : z (aeval k t) ≠ 0 := (mul_ne_zero_iff.mp hzd').1
    have hzq : z (aeval k q) ≠ 0 := (mul_ne_zero_iff.mp hzd').2
    have hcomp_t : z (aeval k t) = aeval (fun j ↦ z (k j)) t := by
      have h : z.comp (aeval k) = aeval (fun j ↦ z (k j)) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.comp_apply, aeval_X]
      simpa only [AlgHom.comp_apply] using
        congrArg (fun f : MvPolynomial σ ℂ →ₐ[ℂ] ℂ => f t) h
    have heq : e (e.symm (fun j ↦ z (k j))) = (fun j ↦ z (k j)) :=
      e.apply_symm_apply (fun j ↦ z (k j))
    have ht_e : aeval (e (e.symm (fun j ↦ z (k j)))) t ≠ 0 := by
      rw [heq, ← hcomp_t]
      exact hzt
    have h2 := hlocal (e.symm (fun j ↦ z (k j))) ht_e
    exact rational_graph_value (e := e) (k := k) (r := r)
      z hz p q b F hrel h2 hzq

end BMSZ.Theory.LeviExtension.Effective
