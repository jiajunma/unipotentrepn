import CombUnipotent.Theory.GoodIntegralOscillatorLadderStep

/-! # Nonnegative diagonal coefficients and vanishing cross terms -/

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

theorem nonnegative_mul {x : ℂ} (hx : Positive.Nonnegative x) {c : ℝ} (hc : 0 ≤ c) :
    Positive.Nonnegative ((c:ℂ) * x) := by
  simp only [Positive.Nonnegative,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,hx.2,mul_zero]
  exact ⟨mul_nonneg hc hx.1,trivial⟩

theorem nonnegative_sum {k : ℕ} {f : Fin k → ℂ} (h : ∀ i, Positive.Nonnegative (f i)) :
    Positive.Nonnegative (∑ i, f i) := by
  rw [Positive.Nonnegative,Complex.re_sum,Complex.im_sum]
  exact ⟨sum_nonneg fun i _ ↦ (h i).1,sum_eq_zero fun i _ ↦ (h i).2⟩

namespace Step
variable {T : Model n →L[ℂ] Model n} (D : Step T)

theorem diagonal {r : ℕ} {u : Model n} (hu : u ∈ grade n r) (h : D.good u) :
    Positive.Nonnegative (Heisenberg.pairing (T u) u) := by
  induction r generalizing u with
  | zero =>
    obtain ⟨c,rfl⟩ := grade_zero hu
    rw [map_smul,pairing_wave,map_smul,map_smul,inner_smul_left,inner_smul_right,
      ← mul_assoc,mul_comm _ c,Complex.mul_conj,← pairing_wave]
    exact nonnegative_mul D.ground (Complex.normSq_nonneg _)
  | succ r ih =>
    have ht := nonnegative_sum fun i ↦ nonnegative_mul
      (ih (down_mem hu _) (D.descend h i)) (D.positive i)
    rw [← D.recurrence hu h u] at ht
    have hp : 0 < 4 * ((r+1:ℕ):ℝ) := by positivity
    have he := nonnegative_mul ht (inv_pos.mpr hp).le
    rw [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_ofNat,inv_mul_cancel_left₀ (by positivity)] at he
    exact he

theorem mixed {r m : ℕ} {u v : Model n} (hu : u ∈ grade n r) (h : D.good u)
    (hv : v ∈ grade n m) (hlt : m < r) : Heisenberg.pairing (T u) v = 0 := by
  induction m generalizing r u v with
  | zero =>
    have he := D.recurrence hu h v
    simp only [lowerAt,down_zero hv,pairing_wave,map_zero,inner_zero_left,mul_zero,
      sum_const_zero] at he
    rw [pairing_wave]
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  | succ m ih =>
    cases r with
    | zero => omega
    | succ r =>
      have he := D.recurrence hu h v
      have hz (i) : Heisenberg.pairing (T (D.lowerAt i u)) (D.lowerAt i v) = 0 :=
        ih (down_mem hu _) (D.descend h i) (down_mem hv _) (by omega)
      simp only [hz,mul_zero,sum_const_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (by positivity)

end Step

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
