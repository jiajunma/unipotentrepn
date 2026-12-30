import Mathlib.GroupTheory.Perm.Fin
import CombUnipotent.Theory.JAMSMonomialIdeal
import CombUnipotent.Theory.JAMSLinearWeyl
import CombUnipotent.Theory.JAMSLinearStrings

/-! # Multiplicity and position of the singleton in the doubled parameter -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Quadratic
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem long_row_nodup (m : ℕ) :
    (UnitaryLift.row m).Nodup := by
  cases m with
  | zero => simp [UnitaryLift.row]
  | succ n =>
      have h : Function.Injective (@StringSpace.twice n) := by
        intro i j he
        apply Fin.ext
        unfold StringSpace.twice at he
        omega
      unfold UnitaryLift.row
      exact Multiset.Nodup.map h (Finset.univ : Finset (Fin (n + 1))).nodup

theorem long_row_zero (m : ℕ) :
    (0 : ℤ) ∈ UnitaryLift.row m ↔ m % 2 = 1 := by
  cases m with
  | zero =>
      simp [UnitaryLift.row]
  | succ n =>
      rw [UnitaryLift.row, Multiset.mem_map]
      constructor
      · rintro ⟨i, _, hi⟩
        simp only [StringSpace.twice] at hi
        omega
      · intro hp
        refine ⟨⟨n / 2, by omega⟩, ?_, ?_⟩
        · simp
        · simp only [StringSpace.twice]
          omega

theorem minor_parameter_sum {n : ℕ} (hn : 2 ≤ n) :
    [n-1, 1].sum = n ∧ ∀ x ∈ [n-1, 1], 0 < x := by
  constructor
  · simp only [List.sum_cons, List.sum_nil]
    omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega

theorem minor_values_length {n : ℕ} (hn : 2 ≤ n) :
    (linearValues [n-1, 1]).length = n := by
  rw [Family.linearValues_length]
  simp only [List.sum_cons, List.sum_nil]
  omega

theorem positions_cons {n : ℕ} {l k : List ℤ} (x : ℤ) (h : ∃ g : Equiv.Perm (Fin n), ∀ i : Fin n,
    l.getD (g i).val 0 = k.getD i.val 0) :
    ∃ g : Equiv.Perm (Fin (n + 1)), ∀ i : Fin (n + 1), (x :: l).getD (g i).val 0 = (x :: k).getD
      i.val 0 := by
  obtain ⟨e, he⟩ := h
  refine ⟨Equiv.Perm.decomposeFin.symm ((0 : Fin (n + 1)), e), ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
      rw [Equiv.Perm.decomposeFin_symm_apply_zero]
      rfl
  | succ j =>
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
      exact he j

theorem positions_trans {n : ℕ} {l k r : List ℤ} (h : ∃ g : Equiv.Perm (Fin n), ∀ i : Fin n, l.getD
    (g i).val 0 = k.getD i.val 0) (h' : ∃ g : Equiv.Perm (Fin n), ∀ i : Fin n, k.getD (g i).val 0 =
    r.getD i.val 0) :
    ∃ g : Equiv.Perm (Fin n), ∀ i : Fin n, l.getD (g i).val 0 = r.getD i.val 0 := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨f.trans e, fun i ↦ (he (f i)).trans (hf i)⟩

theorem singleton_parameter (m : ℕ) :
    UnitaryLift.parameter [m, 1] = {0} + UnitaryLift.row m := by
  have h : UnitaryLift.row 1 = {(0 : ℤ)} := by decide
  rw [UnitaryLift.parameter, UnitaryLift.parameter, UnitaryLift.parameter, h, add_zero, add_comm]

theorem positions_swap {n : ℕ} (x y : ℤ) (l : List ℤ) :
    ∃ g : Equiv.Perm (Fin (n + 2)), ∀ i : Fin (n + 2), (x :: y :: l).getD (g i).val 0 = (y :: x
      :: l).getD i.val 0 := by
  refine ⟨Equiv.swap (0 : Fin (n + 2)) (Fin.succ (0 : Fin (n + 1))), ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Equiv.swap_apply_left]
    rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · rw [Equiv.swap_apply_right]
      rfl
    · have hk : k.succ.succ ≠ (0 : Fin (n + 1)).succ :=
        fun e => Fin.succ_ne_zero k (Fin.succ_injective _ e)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hk]
      rfl

theorem singleton_multiset (m : ℕ) :
    (↑(singletonFirst m) : Multiset ℤ) = {0} + UnitaryLift.row m := by
  rw [singletonFirst, ← Multiset.cons_coe, Multiset.sort_eq, Multiset.singleton_add]

end BMSZ.Theory.Paper.JAMS.Minimal
