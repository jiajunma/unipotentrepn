import CombUnipotent.Theory.JAMSLadderInduction

/-! # The complete block and cross recursions at every weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Highest
open Finset
open scoped ComplexConjugate

theorem ladder_cross {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) (hm : Minors
    (unshift E)) (ht : blockSum E b = -blockSum E a) {B : Positive.Form V} (hp : ∀ x,
    Positive.Nonnegative (B x x)) (hw : ∀ x y, B x (blockSum E a y) = ((((max p q : ℕ) : ℝ) / 2 :
    ℝ) : ℂ) * B x y) (hA : BlockAdjoints E a B) (hB : BlockAdjoints E b B) (hR : ∀ i j x y, B x (E
    (a i) (b j) y) = 0) :
    ∀ (k : ℕ) (u : Fin p) (v : Fin q) (x y : V), ladderForm (fun i j ↦ E (b j) (a i)) B (k+1) (E
      (a u) (b v) x) y = -ladderForm (fun i j ↦ E (b j) (a i)) B k x (E (b v) (a u) y) := by
  intro k u v
  induction k with
  | zero =>
      intro x y
      refine ladder_cross_step (k := 0) (B := B) he ha hb hab hm ht
        (ladder_weight (B := B) he ha hab hw 0)
        (ladder_left_adjoint (B := B) he ha hab hA 0)
        (ladder_right_adjoint (B := B) he hb hab hB 0) u v x y ?_
      rw [ladder_form_zero]
      exact lower_form_cross_sum_base (B := B) hp hR u v x y
  | succ k ih =>
      intro x y
      refine ladder_cross_step (k := k + 1) (B := B) he ha hb hab hm ht
        (ladder_weight (B := B) he ha hab hw (k + 1))
        (ladder_left_adjoint (B := B) he ha hab hA (k + 1))
        (ladder_right_adjoint (B := B) he hb hab hB (k + 1)) u v x y ?_
      exact lower_form_cross_sum_succ (B := B) he hab u v ih x y

theorem ladder_levels {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {E
    : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) (hc : ∀ i j,
    Continuous (E i j)) {B : Positive.Form V} (hC : Continuous (fun z : V × V ↦ B z.1 z.2)) (hp : ∀
    x, Positive.Nonnegative (B x x)) (hw : ∀ x y, B x (blockSum E a y) = ((((max p q : ℕ) : ℝ) / 2
    : ℝ) : ℂ) * B x y) (hA : BlockAdjoints E a B) (hB : BlockAdjoints E b B) :
    ∀ k : ℕ, LadderLevel E a b k (ladderForm (fun i j ↦ E (b j) (a i)) B k) := by
  exact fun k ↦ ladder_level_of_adjoints he ha hab (fun i j ↦ hc (b j) (a i)) hC hp hw (ladder_left_adjoint he ha hab hA) (ladder_right_adjoint he hb hab hB) k

end BMSZ.Theory.Paper.JAMS.Minimal
