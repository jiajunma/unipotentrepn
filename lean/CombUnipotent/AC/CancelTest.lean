import CombUnipotent.AC.OrbitTests
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Removing powers of one test coordinate from a polynomial relation -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}



open MvPolynomial

variable {n : ℕ}

/-- The new first variable can be cancelled on its principal open.
The remaining relation has a nonzero specialization on its zero set. -/
theorem cancel_test {p : MvPolynomial (Fin (n+1)) ℂ} (hp : p ≠ 0) :
    ∃ q : MvPolynomial (Fin (n+1)) ℂ, ∃ r : MvPolynomial (Fin n) ℂ,
      r ≠ 0 ∧ ∀ z : Fin n → ℂ,
        (∀ a : ℂ, a ≠ 0 → eval (Fin.cons a z) p = 0 → eval (Fin.cons a z) q = 0) ∧
        eval (Fin.cons 0 z) q = eval z r := by
  let e := finSuccEquiv ℂ n
  have hn := (map_ne_zero_iff e e.injective).mpr hp
  obtain ⟨u,hu,hn'⟩ := (e p).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 0
  rw [map_zero,sub_zero] at hu hn'
  refine ⟨e.symm u,u.coeff 0,mt Polynomial.X_dvd_iff.mpr hn',fun z ↦ ⟨?_,?_⟩⟩
  · intro a ha h
    rw [eval_eq_eval_mv_eval',hu,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at h
    rw [eval_eq_eval_mv_eval',show finSuccEquiv ℂ n (e.symm u) = u from e.apply_symm_apply _]
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha)
  rw [eval_eq_eval_mv_eval',show finSuccEquiv ℂ n (e.symm u) = u from e.apply_symm_apply _,
    Polynomial.eval_zero_map,Polynomial.coeff_zero_eq_eval_zero]

/-- Substitution preserves polynomial functions without choosing bases. -/
theorem substitute {A ι : Type} [AddCommGroup A] [Module ℂ A] {f : A → ι → ℂ}
    (h : ∀ i, (fun x ↦ f x i) ∈ Zariski.functions A) (p : MvPolynomial ι ℂ) :
    (fun x ↦ eval (f x) p) ∈ Zariski.functions A := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact Zariski.constant _
  | add p q hp hq =>
    simp only [map_add]
    exact (Zariski.functions A).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact (Zariski.functions A).mul_mem hp (h i)

end BMSZ.AC.Boundary
