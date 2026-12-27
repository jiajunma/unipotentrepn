import CombUnipotent.Theory.InductionExceptional

/-! # The half-neutral parameters of the linear and good factors -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen.InductionStep.Neutral

namespace InductionParameter

variable {xs : DualPart} {s : Kind}

/-- Absolute values of the two signs of each nonzero coordinate. -/
theorem abs_reflect (l : List ℕ) : ((reflect l).map Int.natAbs).Perm (l ++ l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih =>
    simp only [reflect,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      Int.natAbs_neg,Int.natAbs_natCast] at ih ⊢
    apply List.Perm.cons
    exact (List.Perm.cons _ ih).trans (List.perm_middle.symm)

/-- The linear block is used once, with its complete signed spectrum. -/
theorem abs_linear (bs : DualPart) :
    ((bs.flatMap spectrum).map Int.natAbs).Perm
      (positives bs ++ positives bs ++ List.replicate (unpaired bs) 0) := by
  apply ((spectrum_list bs).map Int.natAbs).trans
  rw [List.map_append,List.map_replicate]
  exact (abs_reflect _).append_right _

theorem weights (h : DualOrbit xs (root s)) :
    (positives xs).Perm
      (positives (good xs s) ++ positives (bad xs s) ++ positives (bad xs s)) := by
  have H := glRaw_perm (goodRows xs (root s)) (glColumns xs (root s))
  rw [h.decomposition] at H
  simpa only [positives,List.flatMap_append,good,bad] using H.flatMap_right rowWeights

theorem zero_count (h : DualOrbit xs (root s)) :
    zeros xs = zeros (good xs s) + unpaired (bad xs s) := by
  have hl := (weights h).length_eq
  simp only [List.length_append] at hl
  have hd : (good xs s).sum + 2 * (bad xs s).sum = xs.sum := h.dimension
  have hg := length_le (good xs s)
  have hb := length_le (bad xs s)
  unfold zeros unpaired
  omega

/-- Doubled Harish-Chandra coordinates, including zeros in the odd strings. -/
def combined (xs : DualPart) (s : Kind) : List ℤ :=
  values (good xs s) ++ (bad xs s).flatMap spectrum

theorem abs_values (xs : DualPart) : (values xs).map Int.natAbs = parameter xs := by
  simp [values,List.map_map,Function.comp_def]

theorem absolute (h : DualOrbit xs (root s)) :
    ((combined xs s).map Int.natAbs).Perm (parameter xs) := by
  rw [combined,List.map_append,abs_values]
  apply (List.Perm.append_left _ (abs_linear (bad xs s))).trans
  rw [Neutral.parameter,Neutral.parameter,zero_count h,List.replicate_add]
  apply List.Perm.trans _ ((weights h).symm.append_right _)
  simp only [List.append_assoc]
  apply List.Perm.append_left
  simpa only [List.append_assoc] using
    List.perm_append_comm_assoc (List.replicate (zeros (good xs s)) 0)
      (positives (bad xs s) ++ positives (bad xs s)) (List.replicate (unpaired (bad xs s)) 0)

end InductionParameter

end BMSZ.Theory
