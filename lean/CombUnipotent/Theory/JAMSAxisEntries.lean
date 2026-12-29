import CombUnipotent.Theory.JAMSAxisTrace
import CombUnipotent.Theory.JAMSSignatureSizes

/-! # The integral spectrum and the two opposite contributions to the trace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart
open Module

theorem axis_entry_cast {n : ℕ} (l : List ℤ) (i : Fin n) :
    (axisEntry n l i : ℂ) = leadingPart (fun j ↦ (l.getD j.val 0 : ℂ)) i - leadingPart (fun j ↦
      (l.getD j.val 0 : ℂ)) i.rev := by
  simp only [axisEntry, leadingPart, Int.cast_sub]
  by_cases h₁ : i.val < n / 2
  · by_cases h₂ : i.rev.val < n / 2
    · simp only [if_pos h₁, if_pos h₂, Int.cast_zero]
    · simp only [if_pos h₁, if_neg h₂, Int.cast_zero]
  · by_cases h₂ : i.rev.val < n / 2
    · simp only [if_neg h₁, if_pos h₂, Int.cast_zero]
    · simp only [if_neg h₁, if_neg h₂, Int.cast_zero]

theorem axis_entries_even {n : ℕ} (l : List ℤ) (hn : n = 2 * l.length) :
    List.ofFn (axisEntry n l) = l ++ (l.map fun a ↦ -a).reverse := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_reverse, List.length_map]
    omega
  · intro i h₁ h₂
    have hi : i < n := by
      simpa only [List.length_ofFn] using h₁
    rw [List.getElem_ofFn]
    by_cases h : i < l.length
    · rw [List.getElem_append_left h]
      rw [axis_entry_leading l (by change i < n / 2; omega)]
      exact List.getD_eq_getElem l 0 h
    · let j : Fin n := ⟨i, hi⟩
      change axisEntry n l j = _
      have hrev : j.rev.val = n - (i + 1) := by
        simp [j, Fin.val_rev]
      have hrevn : j.rev.val < n / 2 := by omega
      have hrevl : j.rev.val < l.length := by omega
      have haxis : axisEntry n l j = -axisEntry n l j.rev := by
        simpa only [Fin.rev_rev] using axis_entry_rev l j.rev
      rw [haxis, axis_entry_leading l hrevn]
      rw [List.getD_eq_getElem l 0 hrevl]
      rw [List.getElem_append_right (by omega : l.length ≤ i)]
      rw [List.getElem_reverse]
      rw [List.getElem_map]
      apply congrArg Neg.neg
      congr 1
      all_goals simp only [List.length_map, List.length_reverse]
      all_goals (try rfl)
      all_goals omega

theorem axis_pair_perm (p : List ℕ) :
    ((p.map Int.ofNat) ++ ((p.map Int.ofNat).map fun a ↦ -a)).Perm (Neutral.reflect p) := by
  induction p with
  | nil =>
      change ([] : List ℤ).Perm []
      exact List.Perm.refl _
  | cons a p ih =>
      change (((a : ℤ) :: p.map Int.ofNat) ++
          (-(a : ℤ) :: (p.map Int.ofNat).map fun x => -x)).Perm
        ((a : ℤ) :: -(a : ℤ) :: Neutral.reflect p)
      refine List.Perm.cons (a : ℤ) ?_
      exact (List.perm_middle (l₁ := p.map Int.ofNat) (a := -(a : ℤ))
        (l₂ := (p.map Int.ofNat).map fun x => -x)).trans
        (List.Perm.cons (-(a : ℤ)) ih)

theorem neutral_axis_leading {f : Family} {n : ℕ} (l : List ℤ) {i : Fin n} (hi : i.val < n / 2) :
    (neutralAxis f n l).val.val i i = (l.getD i.val 0 : ℂ) := by
  simp only [neutralAxis, Matrix.diagonal_apply_eq, axis_entry_leading l hi]

end BMSZ.Theory.Paper.JAMS.Family
