import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Unitary.Infinitesimal
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-! # The sorted single string and the augmentation on the Verma relations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.TrivialWeight
open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Orbit
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem ordered_string (m : ℕ) :
    (UnitaryLift.row (m+1)).sort (· ≥ ·) = List.ofFn (fun i : Fin (m+1) ↦ StringSpace.twice i) := by
  unfold UnitaryLift.row
  rw [List.ofFn_eq_map]
  have h (a b : Fin (m + 1)) :
      a ≤ b ↔ StringSpace.twice a ≥ StringSpace.twice b := by
    unfold StringSpace.twice
    omega
  have hsort :
      (Finset.univ : Finset (Fin (m + 1))).val.sort (· ≤ ·) =
        List.finRange (m + 1) :=
    Fin.sort_univ (m + 1)
  simpa only [hsort] using
    (Multiset.map_sort StringSpace.twice
      (Finset.univ : Finset (Fin (m + 1))).val
      (· ≤ ·) (· ≥ ·) (fun a _ b _ ↦ h a b)).symm

theorem string_entry {m : ℕ} (i : Fin (m+1)) :
    (List.ofFn (fun j : Fin (m+1) ↦ StringSpace.twice j)).getD i.val 0 = Family.linear.twiceRho (m+1) i.val := by
  have h : i.val < (List.ofFn (fun j : Fin (m+1) ↦ StringSpace.twice j)).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getD_eq_getElem _ _ h, List.getElem_ofFn]
  simp only [StringSpace.twice, Family.twiceRho, Fin.val_mk, Nat.cast_add, Nat.cast_one]
  omega

theorem zero_weight {n : ℕ} (l : List ℤ)
    (hs : ∀ i : Fin n, l.getD i.val 0 = Family.linear.twiceRho n i.val)
    (x : Family.linear.Lie n) :
    Family.weight l x = 0 := by
  unfold Family.weight
  apply Finset.sum_eq_zero
  intro i _
  rw [hs i, sub_self]
  simp

theorem verma_le_augmentation {n : ℕ} {l : List ℤ}
    (hl : ∀ x : Family.linear.Lie n, Family.weight l x = 0) (ε : Family.linear.U n →ₐ[ℂ] ℂ)
    (he : ∀ x : Family.linear.Lie n, ε (ι ℂ x) = 0) :
    ∀ u ∈ Family.linear.verma n l, ε u = 0 := by
  intro u hu
  unfold Family.verma at hu
  refine Submodule.span_induction (motive := fun u _ ↦ ε u = 0) ?_ ?_ ?_ ?_ hu
  · rintro a ⟨x, _, rfl⟩
    rw [hl, map_zero, sub_zero, he]
  · exact map_zero ε
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro a b _ hb
    rw [smul_eq_mul, map_mul, hb, mul_zero]

end BMSZ.Theory.Paper.JAMS.TrivialWeight
