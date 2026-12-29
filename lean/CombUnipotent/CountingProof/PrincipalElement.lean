import CombUnipotent.CountingProof.PrincipalBound
import CombUnipotent.CountingProof.DualCompletion

/-! # Realizing the principal orbit on every dual standard space

The even-rank condition is checked on the transpose of the principal
diagram. The resulting element attains every power-rank bound at once.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

theorem principal_partition (n : ℕ) (f : Family) (hf : formKind f ≠ .linear) :
    Partition (isOrthogonal f)
      (diagram (principalRows n f) (principal_sorted n f)).transpose.colLens := by
  refine ⟨YoungDiagram.colLens_sorted _, parity_iff_even.mpr ?_⟩
  intro j hj
  rw [ranks, Neutral.transpose_tail]
  cases f with
  | classical s =>
    cases s <;> by_cases h : n = 0 <;>
      simp [principalRows, isOrthogonal, formKind, h] at hj ⊢ <;> omega
  | _ => exact (hf rfl).elim

theorem principal_element (D : Model n f V) :
    ∃ X : lie D, Rows X (principalRows n f) := by
  let xs := principalRows n f
  have hs : xs.SortedGE := principal_sorted n f
  have hp : ∀ d ∈ xs, 0 < d := fun d hd ↦ (principal_rows_parity n f d hd).1
  have hd : xs.sum = finrank ℂ V := (principal_size n f).trans D.size.symm
  by_cases h : formKind f = .linear
  · let e : Neutral.Strings xs ≃ₗ[ℂ] V :=
      LinearEquiv.ofFinrankEq _ _ ((Neutral.strings_dimension hs).trans hd)
    let T := (Neutral.strings xs).E
    have ht : e.conj T ∈ lie D := by rw [lie_linear D h]; trivial
    refine ⟨⟨e.conj T, ht⟩, hs, hp, fun r ↦ ?_⟩
    have he : ∀ x, (e.conj T) (e x) = e (T x) := by
      intro x
      rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact (Jordan.ranks_of_similar (f := e) he r).symm.trans (Neutral.string_powerRank xs r)
  obtain ⟨C, hC⟩ := classical_realization D h
  obtain ⟨T, ht, hr⟩ := (principal_partition n f h).matrix hC.sign
    (by rw [YoungDiagram.sum_colLens_eq_card, YoungDiagram.card_transpose, card_diagram]; exact hd)
  exact ⟨⟨T, (classical_lie_iff hC T).mpr ht⟩, hs, hp, (Neutral.ranks_of_rows hs T).mp hr⟩

theorem principal_exists (D : Model n f V) : ∃ P : Triple D, Principal P := by
  obtain ⟨X, hX⟩ := principal_element D
  obtain ⟨P, _, hp⟩ := rows_triple hX
  exact ⟨P, hp⟩

/-- Simultaneous maximality is taken over the given Lie algebra. -/
theorem principal_ranks_iff (X : lie D) (hx : IsNilpotent X.val) :
    Rows X (principalRows n f) ↔
      ∀ Y : lie D, IsNilpotent Y.val → ∀ r, powerRank Y.val r ≤ powerRank X.val r := by
  constructor
  · intro h Y hy r
    rw [h.ranks]
    exact principal_bound Y hy r
  intro hm
  obtain ⟨Y, hY⟩ := principal_element D
  refine ⟨hY.sorted, hY.positive, fun r ↦ le_antisymm (principal_bound X hx r) ?_⟩
  rw [← hY.ranks]
  exact hm Y hY.columns.nilpotent r

end BMSZ.Counting.DualGroup
