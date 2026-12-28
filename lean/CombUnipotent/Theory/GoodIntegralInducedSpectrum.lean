import CombUnipotent.Theory.GoodIntegralInducedWeights

/-! # Signs and end points of the complete linear strings -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open scoped Classical

namespace Induced
open Neutral InductionParameter

theorem negative (k : ℕ) : ((Neutral.spectrum k).map Neg.neg).Perm (Neutral.spectrum k) := by
  match k with
  | 0 => exact List.Perm.refl _
  | 1 => norm_num [Neutral.spectrum,List.range_succ]
  | k+2 =>
    apply ((spectrum_succ k).map Neg.neg).trans
    apply List.Perm.trans _ (spectrum_succ k).symm
    rw [List.map_cons,List.map_cons,neg_neg]
    exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ (negative k)))

def lifted (k : ℕ) := (Neutral.spectrum k).map (· + 1)
def lowered (k : ℕ) := (Neutral.spectrum k).map (· + -1)

theorem absolute_shift (k : ℕ) :
    ((lowered k).map Int.natAbs).Perm ((lifted k).map Int.natAbs) := by
  have h := (negative k).map (fun a ↦ (a + -1).natAbs)
  rw [List.map_map] at h
  rw [lowered,lifted,List.map_map,List.map_map]
  apply List.Perm.trans h.symm
  have e (x : ℤ) : (-x + -1).natAbs = (x+1).natAbs := by
    rw [← neg_add,Int.natAbs_neg]
  simp only [Function.comp_def,e]
  exact List.Perm.refl _

theorem last_weight (k : ℕ) : Neutral.spectrum (k+1) = lifted k ++ [-(k : ℤ)] := by
  rw [lifted,Neutral.spectrum,Neutral.spectrum,List.range_succ,List.map_append,List.map_singleton,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    omega
  · congr 1
    omega

theorem lowered_last (k : ℕ) : lowered (k+1) = Neutral.spectrum k ++ [-(k+1 : ℤ)] := by
  rw [lowered,Neutral.spectrum,Neutral.spectrum,List.range_succ,List.map_map,List.map_append,List.map_singleton]
  simp only [Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro i _
    omega
  · congr 1
    omega

end Induced
end BMSZ.Theory.GoodIntegral
