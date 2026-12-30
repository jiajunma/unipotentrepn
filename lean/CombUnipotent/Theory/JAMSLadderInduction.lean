import CombUnipotent.Theory.JAMSLadderMove

/-! # Both compact adjoints and the step of the mixed recurrence -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Highest
open Finset
open scoped ComplexConjugate

theorem ladder_cross_reverse {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} {C :
    Positive.Form V} {R G : Module.End ℂ V} (hp : ∀ x, Positive.Nonnegative (B x x)) (hq : ∀ x,
    Positive.Nonnegative (C x x)) (h : ∀ x y, C (R x) y = -B x (G y)) (x y : V) :
    C x (R y) = -B (G x) y := by
  rw [← Positive.hermitian hq x (R y), h, map_neg,
    Positive.hermitian hp (G x) y]

theorem ladder_cross_step {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) (hm : Minors
    (unshift E)) (ht : blockSum E b = -blockSum E a) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y,
    ladderForm (fun i j ↦ E (b j) (a i)) B k x (blockSum E a y) = (ladderWeight p q k : ℂ) *
    ladderForm (fun i j ↦ E (b j) (a i)) B k x y) (hA : BlockAdjoints E a (ladderForm (fun i j ↦ E
    (b j) (a i)) B k)) (hB : BlockAdjoints E b (ladderForm (fun i j ↦ E (b j) (a i)) B k)) (u : Fin
    p) (v : Fin q) (x y : V) (hs : (∑ i : Fin p, ∑ j : Fin q, ladderForm (fun i j ↦ E (b j) (a i))
    B k (E (a u) (b v) (E (b j) (a i) x)) (E (b j) (a i) y)) = -(ladderFactor p q k : ℂ) *
    ladderForm (fun i j ↦ E (b j) (a i)) B k x (E (b v) (a u) y)) :
    ladderForm (fun i j ↦ E (b j) (a i)) B (k+1) (E (a u) (b v) x) y = -ladderForm (fun i j ↦ E
      (b j) (a i)) B k x (E (b v) (a u) y) := by
  have ht' := lower_cross_bracket he ha hb hab hA hB u v x y
  have hz := lower_commutator_value he ha hab hm ht hw u v x y
  rw [ladder_normalization, lower_form_split, hs, ht', hz]
  exact ladder_factor_recurrence p q k (ladderForm (fun i j ↦ E (b j) (a i)) B k x (E (b v) (a u) y))

theorem ladder_left_adjoint {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n
    → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) {B : Positive.Form V} (hA : BlockAdjoints E a B)
    (k : ℕ) :
    BlockAdjoints E a (ladderForm (fun i j ↦ E (b j) (a i)) B k) := by
  induction k with
  | zero =>
      rw [ladder_form_zero]
      exact hA
  | succ k ih =>
      rw [ladderForm]
      exact normalized_block_adjoint (lower_left_adjoint he ha hab ih) _

theorem ladder_level_of_adjoints {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin
    n} (he : Relations E) (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j) (hF : ∀ i j,
    Continuous (E (b j) (a i))) {B : Positive.Form V} (hC : Continuous (fun z : V × V ↦ B z.1 z.2))
    (hp : ∀ x, Positive.Nonnegative (B x x)) (hw : ∀ x y, B x (blockSum E a y) = ((((max p q : ℕ) :
    ℝ) / 2 : ℝ) : ℂ) * B x y) (hLeft : ∀ k, BlockAdjoints E a (ladderForm (fun i j ↦ E (b j) (a i))
    B k)) (hRight : ∀ k, BlockAdjoints E b (ladderForm (fun i j ↦ E (b j) (a i)) B k)) (k : ℕ) :
    LadderLevel E a b k (ladderForm (fun i j ↦ E (b j) (a i)) B k) := by
  exact ⟨ladder_continuous (fun i j ↦ E (b j) (a i)) B hF hC k, ladder_nonnegative _ B hp k, ladder_weight he ha hab hw k, hLeft k, hRight k⟩

theorem ladder_opposite_weight {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (ht : blockSum E b = -blockSum
    E a) {k : ℕ} {B : Positive.Form V} (hw : ∀ x y, B x (blockSum E a y) = (ladderWeight p q k : ℂ)
    * B x y) (x y : V) :
    B x (blockSum E b y) = -(ladderWeight p q k : ℂ) * B x y := by
  rw [ht, LinearMap.neg_apply, map_neg, hw, neg_mul]

theorem ladder_right_adjoint {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin
    n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (hb :
    Function.Injective b) (hab : ∀ i j, a i ≠ b j) {B : Positive.Form V} (hB : BlockAdjoints E b B)
    (k : ℕ) :
    BlockAdjoints E b (ladderForm (fun i j ↦ E (b j) (a i)) B k) := by
  induction k with
  | zero =>
      rw [ladder_form_zero]
      exact hB
  | succ k ih =>
      rw [ladderForm]
      exact normalized_block_adjoint (lower_right_adjoint he hb hab ih) _

end BMSZ.Theory.Paper.JAMS.Minimal
