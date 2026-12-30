import CombUnipotent.Theory.JAMSLadderFactors
import CombUnipotent.Theory.JAMSLadderBrackets

/-! # The opposite product polynomial and the cross terms -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Highest
open Finset
open scoped ComplexConjugate

theorem ladder_factor_cancel (p q k : ℕ)(z : ℂ) :
    (ladderFactor p q (k + 1) : ℂ) * ((ladderFactor p q (k + 1) : ℂ)⁻¹ * z) = z := by
  have hn : (ladderFactor p q (k + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ladder_factor_pos p q k).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem ladder_factor_recurrence (p q k : ℕ)(z : ℂ) :
    (ladderFactor p q (k + 1) : ℂ)⁻¹ * ( -(ladderFactor p q k : ℂ) * z + (-(ladderFactor p q (k
      + 1) : ℂ) * z - -(ladderFactor p q k : ℂ) * z)) = -z := by
  have hn : (ladderFactor p q (k + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ladder_factor_pos p q k).ne'
  field_simp [hn] <;> ring

theorem ladder_form_recover {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q →
    Module.End ℂ V) (B : Positive.Form V) (k : ℕ) (x y : V) :
    (ladderFactor p q (k + 1) : ℂ) * ladderForm F B (k+1) x y = lowerForm F (ladderForm F B k) x
      y := by
  have hn : (ladderFactor p q (k + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ladder_factor_pos p q k).ne'
  rw [ladder_form_succ, lower_form_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem ladder_polynomial {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (hm : Minors (unshift E)) (hab : ∀ i j,
    a i ≠ b j) (ht : blockSum E b = -blockSum E a) :
    (∑ i : Fin p, ∑ j : Fin q, E (a i) (b j) * E (b j) (a i)) = (-(((blockSum E a) - ((p : ℂ) /
      2) • (1 : Module.End ℂ V)) * ((blockSum E a) - ((q : ℂ) / 2) • (1 : Module.End ℂ V)))) := by
  simpa only [Fintype.card_fin] using opposite_product hm a b hab ht

theorem ladder_polynomial_succ {p q : ℕ} {k : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {B :
    Positive.Form V} {D : Module.End ℂ V} (hw : ∀ x y, B x (D y) = (ladderWeight p q k : ℂ) * B x
    y) (x y : V) :
    B x ((-(((D + 1) - ((p : ℂ) / 2) • (1 : Module.End ℂ V)) * ((D + 1) - ((q : ℂ) / 2) • (1 :
      Module.End ℂ V)))) y) = -(ladderFactor p q (k + 1) : ℂ) * B x y := by
  have hp (c : ℂ) (z : V) : B x ((D + 1 - c • (1 : Module.End ℂ V)) z) = ((ladderWeight p q (k + 1) : ℂ) - c) * B x z := by
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_add, map_smul, hw, smul_eq_mul, ladder_weight_succ, Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [LinearMap.neg_apply, map_neg, Module.End.mul_apply, hp, hp, ladder_factor_cast]
  ring

theorem ladder_polynomial_value {p q : ℕ} {k : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {B :
    Positive.Form V} {D : Module.End ℂ V} (hw : ∀ x y, B x (D y) = (ladderWeight p q k : ℂ) * B x
    y) (x y : V) :
    B x ((-(((D) - ((p : ℂ) / 2) • (1 : Module.End ℂ V)) * ((D) - ((q : ℂ) / 2) • (1 :
      Module.End ℂ V)))) y) = -(ladderFactor p q k : ℂ) * B x y := by
  have hp (c : ℂ) (z : V) : B x ((D - c • (1 : Module.End ℂ V)) z) = ((ladderWeight p q k : ℂ) - c) * B x z := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hw, smul_eq_mul, sub_mul]
  rw [LinearMap.neg_apply, map_neg, Module.End.mul_apply, hp, hp, ladder_factor_cast]
  ring

theorem lower_bracket_form_sum {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin
    q → Module.End ℂ V) (R : Fin p → Fin q → Module.End ℂ V) (B : Positive.Form V) (G : Module.End
    ℂ V) (x y : V) :
    (∑ i, ∑ j, B x ((G * R i j - R i j * G) (F i j y))) = B x ((∑ i, ∑ j, (G * R i j - R i j *
      G) * F i j) y) := by
  simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]

theorem lower_bracket_sum {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q →
    Module.End ℂ V) (R : Fin p → Fin q → Module.End ℂ V) (G : Module.End ℂ V) (hc : ∀ i j, G * F i
    j = F i j * G) :
    (∑ i, ∑ j, (G * R i j - R i j * G) * F i j) = G * (∑ i, ∑ j, R i j * F i j) - (∑ i, ∑ j, R i
      j * F i j) * G := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact lower_product_bracket G (R i j) (F i j) (hc i j)

theorem lower_form_cross_step {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q
    → Module.End ℂ V) (B : Positive.Form V) (C : Positive.Form V) (R G : Module.End ℂ V) (hc : ∀ i
    j, G * F i j = F i j * G) (had : ∀ x y, B (R x) y = -C x (G y)) (x y : V) :
    (∑ i, ∑ j, B (R (F i j x)) (F i j y)) = -lowerForm F C x (G y) := by
  rw [lower_form_apply]
  simp only [had, Finset.sum_neg_distrib]
  have comm (i : Fin p) (j : Fin q) : G (F i j y) = F i j (G y) :=
    congrArg (fun T : Module.End ℂ V ↦ T y) (hc i j)
  simp only [comm]

theorem lower_form_cross_zero {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q
    → Module.End ℂ V) (B : Positive.Form V) (hp : ∀ x, Positive.Nonnegative (B x x)) (R :
    Module.End ℂ V) (hR : ∀ x y, B x (R y) = 0) (x y : V) :
    (∑ i, ∑ j, B (R (F i j x)) (F i j y)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [← Positive.hermitian hp, hR, map_zero]

theorem lower_form_split {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q →
    Module.End ℂ V) (B : Positive.Form V) (R : Module.End ℂ V) (x y : V) :
    lowerForm F B (R x) y = (∑ i, ∑ j, B (R (F i j x)) (F i j y)) + ∑ i, ∑ j, B ((F i j * R - R
      * F i j) x) (F i j y) := by
  rw [lower_form_apply]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  abel

theorem lower_polynomial_shift {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {D G : Module.End
    ℂ V} (hG : G * D = (D + 1) * G) (x : V) :
    G ((-(((D) - ((p : ℂ) / 2) • (1 : Module.End ℂ V)) * ((D) - ((q : ℂ) / 2) • (1 : Module.End
      ℂ V)))) x) = (-(((D + 1) - ((p : ℂ) / 2) • (1 : Module.End ℂ V)) * ((D + 1) - ((q : ℂ) /
      2) • (1 : Module.End ℂ V)))) (G x) := by
  have h :
      G * (-((D - ((p : ℂ) / 2) • (1 : Module.End ℂ V)) *
        (D - ((q : ℂ) / 2) • (1 : Module.End ℂ V)))) =
      (-(((D + 1) - ((p : ℂ) / 2) • (1 : Module.End ℂ V)) *
        ((D + 1) - ((q : ℂ) / 2) • (1 : Module.End ℂ V)))) * G := by
    rw [mul_neg, neg_mul, ← mul_assoc, lower_product_shift D G hG, mul_assoc,
      lower_product_shift D G hG, mul_assoc]
  simpa only [Module.End.mul_apply] using
    congrArg (fun T : Module.End ℂ V ↦ T x) h

end BMSZ.Theory.Paper.JAMS.Minimal
