import CombUnipotent.Theory.GoodIntegralOscillatorLadderSpectral

/-! # A one-parameter subgroup with the required tangent on each axis -/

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

/-- The tangent is a rational function of the positive eigenvalue. -/
def weight (s a : ℝ) := Real.exp (s * tanh a)

theorem weight_zero (a : ℝ) : weight 0 a = 1 := by simp [weight]

theorem weight_add (a s r : ℝ) : weight (s+r) a = weight s a * weight r a := by
  simp only [weight,add_mul,Real.exp_add]

theorem weight_pair {a b : ℝ} (ha : 0 < a) (he : b * a = 1) (s : ℝ) :
    weight s b * weight s a = 1 := by
  have hb : b = a⁻¹ := (eq_inv_of_mul_eq_one_left he)
  have ht : tanh b = -tanh a := by
    rw [hb]
    unfold tanh
    have hp : 0 < 1+a^2 := by positivity
    have hq : 0 < 1+(a⁻¹)^2 := by positivity
    field_simp
    ring
  rw [weight,weight,← Real.exp_add,ht,mul_neg,neg_add_cancel,Real.exp_zero]

variable {B : Frame n} {a : Fin n → ℝ}
  {P : ℝ → Coord n ≃L[ℝ] Coord n} (he : ∀ s i, P s (B.v i) = weight s (a i) • B.v i)

include he

theorem formula (x : Coord n) (s : ℝ) :
    P s x = ∑ i, weight s (a i) • (dot (B.v i) x • B.v i) := by
  conv_lhs => rw [← B.expansion x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,he,smul_comm]

theorem subgroup (x : Coord n) (s r : ℝ) : P (s+r) x = P s (P r x) := by
  conv_lhs => rw [← B.expansion x]
  conv_rhs => rw [← B.expansion x]
  simp only [map_sum,map_smul,he,weight_add,mul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm (weight s (a i))]

theorem derivative_zero (x : Coord n) :
    HasDerivAt (fun s ↦ P s x) (velocity B (fun i ↦ tanh (a i)) x) 0 := by
  simp only [formula he,velocity]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h : HasDerivAt (fun s ↦ weight s (a i)) (tanh (a i)) 0 := by
    simpa [weight] using ((hasDerivAt_id' (0:ℝ)).mul_const (tanh (a i))).exp
  exact h.smul_const _

theorem derivative (x : Coord n) (s : ℝ) :
    HasDerivAt (fun r ↦ P r x) (velocity B (fun i ↦ tanh (a i)) (P s x)) s := by
  have hz : HasDerivAt (fun r ↦ r-s) 1 s := (hasDerivAt_id' s).sub_const s
  have h := derivative_zero he (P s x)
  have hs : HasDerivAt (fun r ↦ P r (P s x)) (velocity B (fun i ↦ tanh (a i)) (P s x))
      (s-s) := (sub_self s).symm ▸ h
  simpa only [Function.comp_def,one_smul,← subgroup he,sub_add_cancel] using
    hs.scomp (h := fun r ↦ r-s) s hz

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
