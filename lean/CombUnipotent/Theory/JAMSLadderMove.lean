import CombUnipotent.Theory.JAMSLadderPolynomial
import CombUnipotent.Theory.JAMSLadderCompact

/-! # The lowering sum, its weights and the compact and mixed commutators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Highest
open Finset
open scoped ComplexConjugate

theorem ladder_continuous {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (F : Fin p → Fin q → Module.End ℂ V) (B : Positive.Form V) (hF : ∀ i j, Continuous (F i j)) (hC
    : Continuous (fun z : V × V ↦ B z.1 z.2)) (k : ℕ) :
    Continuous (fun z : V × V ↦ ladderForm F B k z.1 z.2) := by
  induction k with
  | zero =>
      rw [ladder_form_zero]
      exact hC
  | succ k ih =>
      simp only [ladderForm]
      exact normalized_form_continuous _ _ (lower_form_continuous F _ hF ih)

theorem ladder_first_trace_weight {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} {k : ℕ} {B : Positive.Form V}
    (hw : ∀ x y, B x (blockSum E a y) = (ladderWeight p q k : ℂ) * B x y) (hA : BlockAdjoints E a
    B) (x y : V) :
    B (blockSum E a x) y = (ladderWeight p q k : ℂ) * B x y := by rw [ladder_trace_adjoint hA, hw]

theorem ladder_level_zero {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} {B : Positive.Form
    V} (hC : Continuous (fun z : V × V ↦ B z.1 z.2)) (hp : ∀ x, Positive.Nonnegative (B x x)) (hw :
    ∀ x y, B x (blockSum E a y) = ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y) (hA : BlockAdjoints
    E a B) (hB : BlockAdjoints E b B)  :
    LadderLevel E a b 0 (ladderForm (fun i j ↦ E (b j) (a i)) B 0) := by
  rw [ladder_form_zero]
  refine ⟨hC, hp, ?_, hA, hB⟩
  simpa only [ladder_weight_zero] using hw

theorem ladder_lower_value {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) (hm : Minors (unshift E)) (ht : blockSum E b =
    -blockSum E a) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y, B x (blockSum E a y) = (ladderWeight
    p q k : ℂ) * B x y) (u : Fin p) (v : Fin q) (x y : V) :
    B x (E (b v) (a u) ((∑ i : Fin p, ∑ j : Fin q, E (a i) (b j) * E (b j) (a i)) y)) =
      -(ladderFactor p q (k + 1) : ℂ) * B x (E (b v) (a u) y) := by
  rw [ladder_polynomial hm hab ht,
    lower_polynomial_shift (p := p) (q := q) (lower_trace_entry he ha hab u v)]
  exact ladder_polynomial_succ hw x _

theorem ladder_nonnegative {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q →
    Module.End ℂ V) (B : Positive.Form V) (hp : ∀ x, Positive.Nonnegative (B x x)) (k : ℕ) :
    ∀ x, Positive.Nonnegative (ladderForm F B k x x) := by
  induction k with
  | zero =>
      rw [ladder_form_zero]
      exact hp
  | succ k ih =>
      rw [ladderForm]
      exact normalized_form_nonnegative _ (ladder_factor_pos p q k) (lower_form_nonnegative F _ ih)

theorem ladder_normalization {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q
    → Module.End ℂ V) (B : Positive.Form V) (k : ℕ) (x y : V) :
    ladderForm F B (k+1) x y = (ladderFactor p q (k + 1) : ℂ)⁻¹ * lowerForm F (ladderForm F B k)
      x y := by
  rw [ladder_form_succ, lower_form_apply]

theorem ladder_operator_value {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin
    n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (hm : Minors (unshift E)) (hab : ∀
    i j, a i ≠ b j) (ht : blockSum E b = -blockSum E a) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y,
    B x (blockSum E a y) = (ladderWeight p q k : ℂ) * B x y) (x y : V) :
    B x ((∑ i : Fin p, ∑ j : Fin q, E (a i) (b j) * E (b j) (a i)) y) = -(ladderFactor p q k :
      ℂ) * B x y := by
  rw [ladder_polynomial hm hab ht]
  exact ladder_polynomial_value hw x y

theorem lower_commutator_value {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) (hm : Minors (unshift E)) (ht : blockSum E b =
    -blockSum E a) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y, B x (blockSum E a y) = (ladderWeight
    p q k : ℂ) * B x y) (u : Fin p) (v : Fin q) (x y : V) :
    B x ((E (b v) (a u) * (∑ i : Fin p, ∑ j : Fin q, E (a i) (b j) * E (b j) (a i)) - (∑ i : Fin
      p, ∑ j : Fin q, E (a i) (b j) * E (b j) (a i)) * E (b v) (a u)) y) = -(ladderFactor p q (k
      + 1) : ℂ) * B x (E (b v) (a u) y) - -(ladderFactor p q k : ℂ) * B x (E (b v) (a u) y) := by
  rw [LinearMap.sub_apply, map_sub, Module.End.mul_apply, Module.End.mul_apply,
    ladder_polynomial hm hab ht,
    lower_polynomial_shift (p := p) (q := q)
      (lower_trace_entry he ha hab u v),
    ladder_polynomial_succ hw, ladder_polynomial_value hw]

theorem lower_cross_bracket {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) {B : Positive.Form
    V} (hA : BlockAdjoints E a B) (hB : BlockAdjoints E b B) (u : Fin p) (v : Fin q) (x y : V) :
    (∑ i : Fin p, ∑ j : Fin q, B ((E (b j) (a i) * E (a u) (b v) - E (a u) (b v) * E (b j) (a
      i)) x) (E (b j) (a i) y)) = B x ((E (b v) (a u) * (∑ i : Fin p, ∑ j : Fin q, E (a i) (b j)
      * E (b j) (a i)) - (∑ i : Fin p, ∑ j : Fin q, E (a i) (b j) * E (b j) (a i)) * E (b v) (a
      u)) y) := by
  simp only [lower_raise_adjoint he ha hb hA hB]
  have hs := lower_bracket_sum (fun i j ↦ E (b j) (a i)) (fun i j ↦ E (a i) (b j)) (E (b v) (a u)) (fun i j ↦ lower_lower_entry he hab u v i j)
  have hs' := lower_bracket_form_sum (fun i j ↦ E (b j) (a i)) (fun i j ↦ E (a i) (b j)) B (E (b v) (a u)) x y
  rw [hs] at hs'
  exact hs'

theorem lower_form_cross_sum_base {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} {B : Positive.Form V} (hp : ∀
    x, Positive.Nonnegative (B x x)) (hR : ∀ i j x y, B x (E (a i) (b j) y) = 0) (u : Fin p) (v :
    Fin q) (x y : V) :
    (∑ i : Fin p, ∑ j : Fin q, B (E (a u) (b v) (E (b j) (a i) x)) (E (b j) (a i) y)) =
      -(ladderFactor p q 0 : ℂ) * B x (E (b v) (a u) y) := by
  have h := lower_form_cross_zero (fun i j ↦ E (b j) (a i)) B hp (E (a u) (b v)) (hR u v) x y
  simpa only [ladder_factor_zero, Complex.ofReal_zero, neg_zero, zero_mul] using h

theorem lower_form_cross_sum_succ {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (hab : ∀ i
    j, a i ≠ b j) {k : ℕ} {B : Positive.Form V} (u : Fin p) (v : Fin q) (had : ∀ x y, ladderForm
    (fun i j ↦ E (b j) (a i)) B (k+1) (E (a u) (b v) x) y = -ladderForm (fun i j ↦ E (b j) (a i)) B
    k x (E (b v) (a u) y)) (x y : V) :
    (∑ i : Fin p, ∑ j : Fin q, ladderForm (fun i j ↦ E (b j) (a i)) B (k+1) (E (a u) (b v) (E (b
      j) (a i) x)) (E (b j) (a i) y)) = -(ladderFactor p q (k + 1) : ℂ) * ladderForm (fun i j ↦
      E (b j) (a i)) B (k+1) x (E (b v) (a u) y) := by
  have h := lower_form_cross_step (fun i j ↦ E (b j) (a i))
    (ladderForm (fun i j ↦ E (b j) (a i)) B (k + 1))
    (ladderForm (fun i j ↦ E (b j) (a i)) B k)
    (E (a u) (b v)) (E (b v) (a u))
    (fun i j ↦ lower_lower_entry he hab u v i j) had x y
  rw [← ladder_form_recover, ← neg_mul] at h
  exact h

theorem lower_left_adjoint {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) {B : Positive.Form V} (hA : BlockAdjoints E a B)
    :
    BlockAdjoints E a (lowerForm (fun i j ↦ E (b j) (a i)) B) := by
  intro u v x y
  apply sub_eq_zero.mp
  simp only [lower_form_apply, ← Finset.sum_sub_distrib]
  simp only [left_compact_defect he ha hab hA]
  exact left_defect_sum (E := E) (a := a) (b := b) (B := B) u v x y

theorem lower_right_adjoint {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (hb :
    Function.Injective b) (hab : ∀ i j, a i ≠ b j) {B : Positive.Form V} (hB : BlockAdjoints E b B)
    :
    BlockAdjoints E b (lowerForm (fun i j ↦ E (b j) (a i)) B) := by
  intro u v x y
  apply sub_eq_zero.mp
  simp only [lower_form_apply, ← Finset.sum_sub_distrib]
  simp only [right_compact_defect he hb hab hB]
  exact right_defect_sum (E := E) (a := a) (b := b) (B := B) u v x y

theorem ladder_weight {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) {B : Positive.Form V} (hw : ∀ x y, B x (blockSum
    E a y) = ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y) (k : ℕ) :
    ∀ x y, ladderForm (fun i j ↦ E (b j) (a i)) B k x (blockSum E a y) = (ladderWeight p q k :
      ℂ) * ladderForm (fun i j ↦ E (b j) (a i)) B k x y := by
  induction k with
  | zero =>
    rw [ladder_form_zero, ladder_weight_zero]
    exact hw
  | succ k ih =>
    rw [ladderForm]
    intro x y
    exact normalized_block_weight (lower_form_weight (b := b) he ha hab ih) _ x y

end BMSZ.Theory.Paper.JAMS.Minimal
