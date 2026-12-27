import CombUnipotent.CrossAction.CanonicalMoves

/-! # Generate columns from standard vectors and isolate one leading coefficient -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table

variable {A I : Type} [Fintype A] {H : I → A → A → Ring} {U : Set A}

theorem act_on_seed (h : A → A → Ring) (i : A) : act h (seed i) = h i := by
  ext j : 1
  rw [act,Finset.sum_eq_single i]
  · simp [seed]
  · intro l _ hl
    simp [seed,hl.symm]
  simp

theorem Reached.sub {x y : A → Ring} (hx : Reached H U x) (hy : Reached H U y) :
    Reached H U (x - y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem Reached.sum {x : A → A → Ring} (s : Finset A)
    (h : ∀ i ∈ s, Reached H U (x i)) :
    Reached H U (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h _ (by simp)) (ih (fun j hj ↦ h j (by simp [hj])))

theorem Reached.span {x : A → Ring} (h : ∀ i, x i ≠ 0 → Reached H U (seed i)) :
    Reached H U x := by
  have e : ∑ i, x i • seed i = x := by
    ext j : 1
    rw [Finset.sum_apply,sum_eq_single j]
    · simp [seed]
    · intro i _ hi
      simp [seed,hi]
    simp
  rw [← e]
  apply Reached.sum
  intro k _
  by_cases hk : x k = 0
  · rw [hk,zero_smul]
    exact .zero
  exact (h k hk).scale _

theorem Reached.isolate {x : A → Ring} (hx : Reached H U x) {i : A} (h : x i ≠ 0)
    (lower : ∀ j, x j ≠ 0 → j ≠ i → Reached H U (seed j)) : Reached H U (seed i) := by
  have hs : Reached H U (x - x i • seed i) := by
    apply Reached.span
    intro j hj
    by_cases he : i = j
    · subst j
      simp [seed] at hj
    exact lower j (by simpa [seed,he] using hj) (Ne.symm he)
  exact .cancel (x i) h (by simpa using hx.sub hs)

end Canonical

end BMSZ.Counting.CrossAction
