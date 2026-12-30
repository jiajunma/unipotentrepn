import CombUnipotent.Theory.JAMSLadderFactors
import CombUnipotent.Theory.JAMSLadderBrackets

/-! # Moving compact entries and the partial trace through the lower sum -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Highest
open Finset
open scoped ComplexConjugate

theorem ladder_shifted_weight {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} {D :
    Module.End ℂ V} {r : ℂ} (hw : ∀ x y, B x (D y) = r * B x y) (c : ℂ) (x y : V) :
    B x ((D - c • (1 : Module.End ℂ V)) y) = (r-c) * B x y := by rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hw, smul_eq_mul, sub_mul]

theorem ladder_trace_adjoint {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {B : Positive.Form V} (hA : BlockAdjoints E a B) (x y :
    V) :
    B (blockSum E a x) y = B x (blockSum E a y) := by
  exact trace_adjoint B (fun i ↦ E (a i) (a i)) (fun i ↦ hA i i) x y

theorem left_defect_sum {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} {B : Positive.Form V} (u v : Fin p) (x
    y : V) :
    (∑ i : Fin p, ∑ j : Fin q, ((if i = u then B (E (b j) (a v) x) (E (b j) (a i) y) else 0) -
      (if i = v then B (E (b j) (a i) x) (E (b j) (a u) y) else 0))) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.sum_sub_distrib]
  simp

theorem lower_entry_weight {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y, B x
    (blockSum E a y) = (ladderWeight p q k : ℂ) * B x y) (i : Fin p) (j : Fin q) (x y : V) :
    B x (E (b j) (a i) (blockSum E a y)) = (ladderWeight p q (k + 1) : ℂ) * B x (E (b j) (a i)
      y) := by
  rw [lower_trace_apply he ha hab i j y, map_add, hw, ladder_weight_succ, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]

theorem lower_form_weight {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y, B x
    (blockSum E a y) = (ladderWeight p q k : ℂ) * B x y) (x y : V) :
    lowerForm (fun i j ↦ E (b j) (a i)) B x (blockSum E a y) = (ladderWeight p q (k + 1) : ℂ) *
      lowerForm (fun i j ↦ E (b j) (a i)) B x y := by
  rw [lower_form_apply, lower_form_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lower_trace_apply he ha hab i j y, map_add, hw, ladder_weight_succ, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]

theorem normalized_block_adjoint {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {B : Positive.Form V} (hA : BlockAdjoints E a B) (c
    : ℂ) :
    BlockAdjoints E a (c • B) := by
  intro i j x y
  simp only [LinearMap.smul_apply, hA i j]

theorem normalized_block_weight {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} {D :
    Module.End ℂ V} {r : ℂ} (hw : ∀ x y, B x (D y) = r * B x y) (c : ℂ) (x y : V) :
    (c • B) x (D y) = r * (c • B) x y := by
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hw]
  ring

theorem right_compact_defect {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin
    n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (hb :
    Function.Injective b) (hab : ∀ i j, a i ≠ b j) {B : Positive.Form V} (hB : BlockAdjoints E b B)
    (i : Fin p) (j : Fin q) (u v : Fin q) (x y : V) :
    B (E (b j) (a i) (E (b u) (b v) x)) (E (b j) (a i) y) - B (E (b j) (a i) x) (E (b j) (a i)
      (E (b v) (b u) y)) = (if u = j then B (E (b j) (a i) x) (E (b v) (a i) y) else 0) - (if v
      = j then B (E (b u) (a i) x) (E (b j) (a i) y) else 0) := by
  have h1 := sub_eq_iff_eq_add.mp (lower_right_apply he hb hab i j u v x)
  have h2 := sub_eq_iff_eq_add.mp (lower_right_apply he hb hab i j v u y)
  rw [h1, h2, map_add, LinearMap.add_apply, map_add, hB u v]
  split_ifs <;> simp only [map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply, neg_zero] <;> abel

theorem right_defect_sum {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} {B : Positive.Form V} (u v : Fin q) (x
    y : V) :
    (∑ i : Fin p, ∑ j : Fin q, ((if u = j then B (E (b j) (a i) x) (E (b v) (a i) y) else 0) -
      (if v = j then B (E (b u) (a i) x) (E (b j) (a i) y) else 0))) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.sum_sub_distrib]
  simp

theorem left_compact_defect {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) {B : Positive.Form V} (hA : BlockAdjoints E a B)
    (i : Fin p) (j : Fin q) (u v : Fin p) (x y : V) :
    B (E (b j) (a i) (E (a u) (a v) x)) (E (b j) (a i) y) - B (E (b j) (a i) x) (E (b j) (a i)
      (E (a v) (a u) y)) = (if i = u then B (E (b j) (a v) x) (E (b j) (a i) y) else 0) - (if i
      = v then B (E (b j) (a i) x) (E (b j) (a u) y) else 0) := by
  have h1 := sub_eq_iff_eq_add.mp (lower_left_apply he ha hab i j u v x)
  have h2 := sub_eq_iff_eq_add.mp (lower_left_apply he ha hab i j v u y)
  rw [h1, h2, map_add, LinearMap.add_apply, map_add, hA u v]
  split_ifs <;> (try simp only [map_zero, LinearMap.zero_apply]) <;> abel

theorem lower_raise_adjoint {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hb : Function.Injective b) {B : Positive.Form V} (hA : BlockAdjoints E a
    B) (hB : BlockAdjoints E b B) (i : Fin p) (j : Fin q) (u : Fin p) (v : Fin q) (x y : V) :
    B ((E (b j) (a i) * E (a u) (b v) - E (a u) (b v) * E (b j) (a i)) x) y = B x ((E (b v) (a
      u) * E (a i) (b j) - E (a i) (b j) * E (b v) (a u)) y) := by
  rw [lower_raise_entry he ha hb i j u v, lower_raise_entry he ha hb u v i j]
  simp only [@eq_comm _ u i, @eq_comm _ j v]
  unfold BlockAdjoints at hA hB
  split_ifs <;>
    simp only [LinearMap.sub_apply, LinearMap.zero_apply, map_sub, map_zero, hA, hB]

end BMSZ.Theory.Paper.JAMS.Minimal
