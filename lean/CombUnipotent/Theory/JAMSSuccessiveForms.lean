import CombUnipotent.Theory.JAMSLadderCross

/-! # The normalized successive forms and both cross identities -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Highest
open Finset
open scoped ComplexConjugate

theorem successive_forms {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) (hc : ∀ i j,
    Continuous (E i j)) (hm : Minors (unshift E)) (ht : blockSum E b = -blockSum E a) {B :
    Positive.Form V} (hC : Continuous (fun z : V × V ↦ B z.1 z.2)) (hp : ∀ x, Positive.Nonnegative
    (B x x)) (hw : ∀ x y, B x (blockSum E a y) = ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y) (hA :
    BlockAdjoints E a B) (hB : BlockAdjoints E b B) (hR : ∀ i j x y, B x (E (a i) (b j) y) = 0) :
    (∀ k : ℕ, LadderLevel E a b k (ladderForm (fun i j ↦ E (b j) (a i)) B k)) ∧ (∀ (k : ℕ) (u :
      Fin p) (v : Fin q) (x y : V), ladderForm (fun i j ↦ E (b j) (a i)) B (k+1) (E (a u) (b v)
      x) y = -ladderForm (fun i j ↦ E (b j) (a i)) B k x (E (b v) (a u) y)) := by
  exact ⟨ladder_levels he ha hb hab hc hC hp hw hA hB,
    ladder_cross he ha hb hab hm ht hp hw hA hB hR⟩

theorem successive_forms_reverse {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n →
    Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) (hm : Minors
    (unshift E)) (ht : blockSum E b = -blockSum E a) {B : Positive.Form V} (hp : ∀ x,
    Positive.Nonnegative (B x x)) (hw : ∀ x y, B x (blockSum E a y) = ((((max p q : ℕ) : ℝ) / 2 :
    ℝ) : ℂ) * B x y) (hA : BlockAdjoints E a B) (hB : BlockAdjoints E b B) (hR : ∀ i j x y, B x (E
    (a i) (b j) y) = 0) :
    ∀ (k : ℕ) (u : Fin p) (v : Fin q) (x y : V), ladderForm (fun i j ↦ E (b j) (a i)) B (k+1) x
      (E (a u) (b v) y) = -ladderForm (fun i j ↦ E (b j) (a i)) B k (E (b v) (a u) x) y := by
  intro k u v x y
  let F := fun i j ↦ E (b j) (a i)
  exact ladder_cross_reverse (R := E (a u) (b v)) (G := E (b v) (a u))
    (ladder_nonnegative F B hp k) (ladder_nonnegative F B hp (k + 1))
    (ladder_cross he ha hb hab hm ht hp hw hA hB hR k u v) x y

end BMSZ.Theory.Paper.JAMS.Minimal
