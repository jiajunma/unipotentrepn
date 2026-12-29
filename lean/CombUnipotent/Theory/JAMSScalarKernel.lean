import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Unitary.Infinitesimal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Sort

/-! # Neutral strings, weight sums and the identity in the invariant kernel -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.SplitCenter
open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Orbit
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem neutral_sum (xs : DualPart) :
    ((UnitaryLift.parameter xs).sort (· ≥ ·)).sum = 0 := by
  have hneg : ∀ s : Multiset ℤ, (s.map Neg.neg).sum = -s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, add_comm]
  have h := hneg (UnitaryLift.parameter xs)
  rw [UnitaryLift.dual_parameter xs] at h
  have hs : (UnitaryLift.parameter xs).sum = 0 := by omega
  rw [← Multiset.sum_coe, Multiset.sort_eq]
  exact hs

theorem neutral_length (xs : DualPart) :
    ((UnitaryLift.parameter xs).sort (· ≥ ·)).length = xs.sum := by
  rw [Multiset.length_sort, UnitaryLift.size xs]

theorem weight_entry_sum {n : ℕ} (l : List ℤ) (hl : l.length = n) :
    (∑ i : Fin n, l.getD i.val 0) = l.sum := by
  subst n
  have h : (fun i : Fin l.length ↦ l.getD i.val 0) = l.get := by
    funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some] <;> rfl
  rw [← List.sum_ofFn, h, List.ofFn_get]

theorem linear_weight_scalar {n : ℕ} (l : List ℤ) (hl : l.length = n)
    (hs : (∑ i : Fin n, l.getD i.val 0) = 0)
    (hr : (∑ i : Fin n, Family.linear.twiceRho n i.val) = 0) (x : Family.linear.Lie n)
    (hx : x.val = 1) :
    Family.weight l x = 0 := by
  have hi : ∀ i : Fin n, i.val < l.length := by
    intro i
    rw [hl]
    exact i.isLt
  have hsub : (∑ i : Fin n, (l.getD i.val 0 - Family.linear.twiceRho n i.val)) = 0 := by
    rw [Finset.sum_sub_distrib, hs, hr, sub_self]
  unfold Family.weight
  simp only [hi, if_true, hx, Matrix.one_apply_eq, mul_one]
  rw [← Finset.sum_div, ← Int.cast_sum, hsub, Int.cast_zero, zero_div]

theorem identity_bracket {n : ℕ} (x : Family.linear.Lie n) (hx : x.val = 1)
    (y : Family.linear.Lie n) :
    ⁅y, x⁆ = 0 := by
  apply Subtype.ext
  change y.val * x.val - x.val * y.val = 0
  rw [hx, mul_one, one_mul, sub_self]

theorem fixed_scalar_generator {n : ℕ} (x : Family.linear.Lie n) (hx : x.val = 1)
    (a : Family.linear.U n ≃ₐ[ℂ] Family.linear.U n) (ha : Family.Adjoint a) :
    a (ι ℂ x) = ι ℂ x := by
  obtain ⟨g, -, hg⟩ := ha
  obtain ⟨y, hy, he⟩ := hg x
  have hmul : y.val * g.val = x.val * g.val := by
    simpa [hx] using hy
  have hmul' := congrArg (fun A : Mat n => A * g.inv) hmul
  have hyx : y = x := Subtype.ext (by
    simpa [mul_assoc, g.val_inv, mul_one] using hmul')
  rw [he, hyx]

theorem verma_scalar_generator {n : ℕ} (l : List ℤ) (x : Family.linear.Lie n) (hx : x.val = 1)
    (hw : Family.weight l x = 0) :
    ι ℂ x ∈ Family.linear.verma n l := by
  apply Submodule.subset_span
  refine ⟨x, ?_, ?_⟩
  · intro i j hji
    simp [hx, Matrix.one_apply, hji.ne, hji.ne']
  · simp [hw]

theorem killed_scalar_generator {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {l : List ℤ}
    {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hd : Family.Killed l d)
    (x : Family.linear.Lie n) (hx : ι ℂ x ∈ Family.linear.kernel n l) (v : V) :
    d (ι ℂ x) v = 0 := by
  obtain ⟨I, hI, hkill⟩ := hd
  exact hkill _ (hI.1.2.1 hx) v

end BMSZ.Theory.Paper.JAMS.SplitCenter
