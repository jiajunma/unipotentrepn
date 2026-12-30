import CombUnipotent.Theory.JAMSSuccessiveForms
import CombUnipotent.Theory.JAMSWeightedDerivative

/-! # The factors, positive forms and polynomial recurrence of the integrals -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal
open MeasureTheory Filter Topology
open scoped ComplexConjugate

theorem mass_absorption_cancel {x D R I J K : ℝ} (hx : 0 ≤ x) (hD : 0 < D) (hI : 0 ≤ I) (hR : x*R ≤
    (x+K)*D) (h : D*J ≤ R*I) :
    x*J ≤ (x+K)*I := by
  apply (mul_le_mul_iff_right₀ hD).mp
  linarith only [mul_le_mul_of_nonneg_left h hx, mul_le_mul_of_nonneg_right hR hI]

theorem mass_absorption_constant {x c : ℝ} (hx : 1 ≤ x) (hc : x^2 ≤ c) {d K : ℝ} (hk : 0 ≤ K) (hd :
    d ≤ c + K*x) {L : ℝ} (hl : 0 ≤ L) :
    x*(2*x*d + L*x^2) ≤ (x + (1+2*K+L))*((2*x-1)*c) := by
  have hx0 : 0 ≤ x := by linarith
  have hc0 : 0 ≤ c := (sq_nonneg _).trans hc
  have h₁ := mul_le_mul_of_nonneg_left hd (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hx hc0
  have h₃ := mul_le_mul_of_nonneg_left hc hx0
  have h₄ := mul_le_mul_of_nonneg_left (show x*x^2 ≤ (2*x-1)*c by linarith only [h₂,h₃])
    (show 0 ≤ 2*K+L by positivity)
  linarith only [h₁,h₂,h₄]

theorem mass_absorption_positive {x c : ℝ} (hx : 1 ≤ x) (hc : x^2 ≤ c) :
    0 < (2*x-1)*c := by
  have h : 0 < x := by linarith
  exact mul_pos (by linarith) (lt_of_lt_of_le (pow_pos h 2) hc)

theorem mass_bernoulli {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    (x+(d:ℝ))*x^d ≤ x*(x+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show (0 : ℝ) ≤ x + 1 by positivity)
    have hd : 0 ≤ (d : ℝ) * x ^ d :=
      mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hx d)
    linarith only [h, hd]

theorem mass_power_iteration (I : ℕ → ℝ) (hp : ∀ k, 0 ≤ I k) (d : ℕ) (h : ∀ k : ℕ, ((k:ℝ)+1)*I
    (k+1) ≤ ((k:ℝ)+1+(d:ℝ))*I k) (hb : ∀ x : ℝ, 0 ≤ x → (x+(d:ℝ))*x^d ≤ x*(x+1)^d) (k : ℕ) :
    I k ≤ ((k:ℝ)+1)^d * I 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    have hx : 0 < (k : ℝ) + 1 := by positivity
    apply (mul_le_mul_iff_right₀ hx).mp
    have ha : 0 ≤ (k : ℝ) + 1 + (d : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left ih ha
    have h3 := mul_le_mul_of_nonneg_right (hb ((k : ℝ) + 1) hx.le) (hp 0)
    linarith only [h k, h2, h3]

theorem mass_square_abs {a b t s u : ℝ} (h : ∀ z : ℝ, 0 ≤ z^2*a + s^2*b + 2*z*s*u) :
    2*t*s*|u| ≤ t^2*a+s^2*b := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith only [h (-t)]
  · rw [abs_of_nonpos hu]
    linarith only [h t]

theorem mass_square_re {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (hp : ∀ x,
    Positive.Nonnegative (B x x)) (x y : V) (t s : ℝ) :
    0 ≤ t ^ 2 * (B x x).re + s ^ 2 * (B y y).re + 2*t*s*(B x y).re := by
  have h := (hp ((t : ℂ) • x + (s : ℂ) • y)).1
  have hr : (B y x).re = (B x y).re := by
    simpa only [Complex.conj_re] using congrArg Complex.re (Positive.hermitian hp x y)
  simp only [map_add, map_smulₛₗ, RingHom.id_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hr] at h
  linarith only [h]

theorem next_factor_lower (p q k : ℕ) :
    ((k:ℝ)+1)^2 ≤ ladderFactor p q (k+1) := by
  unfold ladderFactor ladderWeight
  rw [Nat.cast_add, Nat.cast_one]
  have ha : (p : ℝ) ≤ ((max p q : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left p q)
  have hb : (q : ℝ) ≤ ((max p q : ℕ) : ℝ) := by
    exact_mod_cast (le_max_right p q)
  rw [pow_two]
  apply mul_le_mul
  · linarith
  · linarith
  · positivity
  · linarith [Nat.cast_nonneg (α := ℝ) k]

theorem reverse_factor_nonneg (p q k : ℕ) :
    0 ≤ (ladderWeight p q k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2) := by
  unfold ladderWeight
  positivity

theorem reverse_factor_upper (p q k : ℕ) :
    (ladderWeight p q k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2) ≤ (((k:ℝ)+1) + ((max p q :
      ℕ):ℝ))^2 := by
  unfold ladderWeight
  have ha : (p : ℝ) ≤ ((max p q : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left p q)
  have hb : (q : ℝ) ≤ ((max p q : ℕ) : ℝ) := by
    exact_mod_cast (le_max_right p q)
  rw [pow_two]
  apply mul_le_mul
  · linarith
  · linarith
  · positivity
  · positivity

theorem square_linear_remainder {x : ℝ} (hx : 1 ≤ x) {a : ℝ} (ha : 0 ≤ a) :
    (x+a)^2 ≤ x^2 + (2*a+a^2)*x := by
  have h := mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  nlinarith only [h]

theorem mass_square_im {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (hp : ∀ x,
    Positive.Nonnegative (B x x)) (x y : V) (t s : ℝ) :
    0 ≤ t ^ 2 * (B x x).re + s ^ 2 * (B y y).re - 2*t*s*(B x y).im := by
  have h := (hp ((t : ℂ) • x + ((s : ℂ) * Complex.I) • y)).1
  have hr : -(B y x).im = (B x y).im := by
    simpa only [Complex.conj_im] using congrArg Complex.im (Positive.hermitian hp x y)
  simp only [map_add, map_smulₛₗ, RingHom.id_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im] at h
  have hf := congrArg (fun u : ℝ ↦ t * s * u) hr
  linarith only [h, hf]

end BMSZ.Theory.Paper.JAMS
