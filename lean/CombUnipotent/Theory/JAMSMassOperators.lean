import CombUnipotent.Theory.JAMSMassDerivative
import CombUnipotent.Theory.JAMSMassFactors

/-! # The reversed product and the scalar recurrence for the masses -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Minimal BMSZ.Theory.Paper.JAMS.RankTwo
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest

theorem mass_iteration (I : ℕ → ℝ) (hp : ∀ k, 0 ≤ I k) (d : ℕ) (h : ∀ k : ℕ, ((k:ℝ)+1)*I (k+1) ≤
    ((k:ℝ)+1+(d:ℝ))*I k) (k : ℕ) :
    I k ≤ ((k:ℝ)+1)^d * I 0 := by
  exact mass_power_iteration I hp d h (fun _ hx => mass_bernoulli hx d) k

theorem mass_natural_exponent (p q : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ d : ℕ, (1+2*(2 * ((max p q : ℕ):ℝ) + ((max p q : ℕ):ℝ)^2)+L) ≤ (d:ℝ) := by exact exists_nat_ge _

theorem mass_next_coefficient (p q k : ℕ) :
    0 < (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) := by
  exact mass_absorption_positive (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (next_factor_lower p q k)

theorem mass_recurrence_step (p q k : ℕ) (L : ℝ) (hL : 0 ≤ L) (d : ℕ) (hd : (1+2*(2 * ((max p q :
    ℕ):ℝ) + ((max p q : ℕ):ℝ)^2)+L) ≤ (d:ℝ)) (hgap : ((ladderWeight p q k + (p:ℝ)/2) *
    (ladderWeight p q k + (q:ℝ)/2)) ≤ ladderFactor p q (k+1) + (2 * ((max p q : ℕ):ℝ) + ((max p q :
    ℕ):ℝ)^2) * ((k:ℝ)+1)) {I J : ℝ} (hi : 0 ≤ I) (hb : (2*((k:ℝ)+1)-1)*ladderFactor p q (k+1) * J ≤
    (2*((k:ℝ)+1)*((ladderWeight p q k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2)) + L*((k:ℝ)+1)^2)
    * I) :
    ((k:ℝ)+1) * J ≤ (((k:ℝ)+1) + (d:ℝ))*I := by
  have hx : 1 ≤ (k:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hc := next_factor_lower p q k
  have hx0 : 0 ≤ (k:ℝ)+1 := by positivity
  have hu := mass_absorption_constant (K := 2*((max p q : ℕ):ℝ)+((max p q : ℕ):ℝ)^2) hx hc (by positivity) hgap hL
  have hp := mass_absorption_positive hx hc
  exact (mass_absorption_cancel hx0 hp hi hu hb).trans
    (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hd) hi)

theorem mass_reverse_evaluation {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (ht : blockSum E b = -blockSum
    E a) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y, B x (blockSum E a y) = (ladderWeight p q k : ℂ)
    * B x y) (x : V) :
    B x ((-((blockSum E b - ((q:ℂ)/2) • (1 : Module.End ℂ V)) * (blockSum E b - ((p:ℂ)/2) • (1 :
      Module.End ℂ V)))) x) = -(((ladderWeight p q k + (p:ℝ)/2) * (ladderWeight p q k +
      (q:ℝ)/2)) : ℂ) * B x x := by
  have h (c : ℂ) (z : V) : B x ((blockSum E b - c • (1 : Module.End ℂ V)) z) =
      (-(ladderWeight p q k : ℂ) - c) * B x z := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul,
      ladder_opposite_weight ht hw, smul_eq_mul, sub_mul]
  rw [LinearMap.neg_apply, map_neg, Module.End.mul_apply, h, h]
  push_cast
  ring

theorem mass_reverse_polynomial {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (hm : Minors (unshift E)) (hab
    : ∀ i j, a i ≠ b j) (ht : blockSum E b = -blockSum E a) :
    (∑ i : Fin p, ∑ j : Fin q, E (b j) (a i) * E (a i) (b j)) = (-((blockSum E b - ((q:ℂ)/2) •
      (1 : Module.End ℂ V)) * (blockSum E b - ((p:ℂ)/2) • (1 : Module.End ℂ V)))) := by
  rw [Finset.sum_comm]
  apply ladder_polynomial hm (fun i j ↦ (hab j i).symm)
  rw [ht, neg_neg]

theorem mass_velocity_pair {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (R F :
    Module.End ℂ V) (x : V) :
    (B ((R+F) x) (F x) + B x (F ((R+F) x))).re + (B ((Complex.I • (R-F)) x) (F x) + B x (F
      ((Complex.I • (R-F)) x))).im = 2 * ((B (F x) (F x)).re + (B x (F (R x))).re) := by
  rw [mass_velocity_real, mass_velocity_imag]
  ring

theorem mass_real_scalar {d : ℝ} {z w : ℂ} (h : z = -(d:ℂ)*w) :
    z.re = -d * w.re := by
  rw [h]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]

theorem mass_reverse_gap (p q k : ℕ) :
    ((ladderWeight p q k + (p:ℝ)/2) * (ladderWeight p q k + (q:ℝ)/2)) ≤ ladderFactor p q (k+1) +
      (2 * ((max p q : ℕ):ℝ) + ((max p q : ℕ):ℝ)^2) * ((k:ℝ)+1) := by
  have h := square_linear_remainder (x:=(k:ℝ)+1) (a:=((max p q : ℕ):ℝ))
    (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by positivity)
  exact (reverse_factor_upper p q k).trans
    (h.trans (add_le_add (next_factor_lower p q k) (le_refl _)))

theorem mass_successor_diagonal {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin
    q → Module.End ℂ V) (B : Positive.Form V) (k : ℕ) (x : V) :
    (∑ i, ∑ j, (ladderForm F B k (F i j x) (F i j x)).re) = ladderFactor p q (k+1) * (ladderForm
      F B (k+1) x x).re := by
  rw [← mass_diagonal_pullback, ← ladder_form_recover F B k x x]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end BMSZ.Theory.Paper.JAMS
