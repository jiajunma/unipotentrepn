import CombUnipotent.Theory.GoodIntegralOscillatorLadderSum

/-! # Schrödinger pullback by a real change of axes -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

def Pullback (T : Implementer n) (P : Coord n ≃L[ℝ] Coord n) :=
  ∀ (u : Model n) x, T.op u x = u (P x)

namespace Pullback

variable {T : Implementer n} {P : Coord n ≃L[ℝ] Coord n} (h : Pullback T P)

include h

theorem derivative (u : Model n) (x v : Coord n) :
    fderiv ℝ (T.op u) x v = fderiv ℝ u (P x) (P v) := by
  have he : ⇑(T.op u) = ⇑u ∘ ⇑P := funext (h u)
  rw [he,((u.differentiable _).hasFDerivAt.comp x P.hasFDerivAt).fderiv]
  rfl

theorem ground :
    Positive.Nonnegative (Heisenberg.pairing (T.op (Vacuum.vector n)) (Vacuum.vector n)) := by
  let f (x : Coord n) := Vacuum.normal n * exp (Vacuum.exponent (P x)) *
    (Vacuum.normal n * exp (Vacuum.exponent x))
  have hf (x : Coord n) : 0 ≤ f x := by
    unfold f
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have he (x : Coord n) : T.op (Vacuum.vector n) x * star (Vacuum.vector n x) = (f x : ℂ) := by
    rw [h,Vacuum.vector_apply,Vacuum.vector_apply,Complex.star_def,Complex.conj_ofReal]
    exact (Complex.ofReal_mul _ _).symm
  simp only [Heisenberg.pairing,he,integral_complex_ofReal]
  exact ⟨integral_nonneg hf,rfl⟩

variable (o : ∀ v w, dot (P v) (P w) = dot v w)

include o

theorem fixed : T.op (Vacuum.vector n) = Vacuum.vector n := by
  ext x
  rw [h,Vacuum.vector_apply,Vacuum.vector_apply,exponent_eq,exponent_eq,o]

theorem rotate (u : Model n) (v : Coord n) :
    T.op (up v u) = up (P.symm v) (T.op u) := by
  ext x
  rw [h,up_apply,up_apply,h,h.derivative,P.apply_symm_apply,
    ← o (P.symm v),P.apply_symm_apply]

theorem rotate_word (r : ℕ) (j : Fin r → Fin n) : T.op (word n r j) ∈ grade n r := by
  induction r with
  | zero => rw [word,h.fixed o]; exact vacuum_mem
  | succ r ih => rw [word,h.rotate o]; exact up_mem (ih _) _

theorem rotates {N : Submodule ℂ (Model n)} (hc : ∀ u, T.op u - u ∈ N) : Rotates N T := by
  refine ⟨fun r ↦ ?_,hc⟩
  change grade n r ≤ (grade n r).comap T.op.toLinearEquiv.toLinearMap
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact h.rotate_word o _ _

end Pullback

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
