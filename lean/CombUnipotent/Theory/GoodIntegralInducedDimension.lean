import CombUnipotent.Theory.GoodIntegralInducedLabel
import CombUnipotent.Theory.GoodIntegralInducedCenter

/-! # The absolute rank and dimension of the doubled stage -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open GoodOscillator WavefrontRow
open scoped Classical

namespace Induced
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS

variable {A : Stage} {U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup U R s xs q i)
  (u : Z.family.Coordinates k)

abbrev targetRows := rows s (finrank ℂ u.split.flag) A.rows

theorem dimension :
    (U.sig.dim : ℝ) = ((targetRows Z u).sum : ℝ) + U.sig.kind.shift := by
  rw [targetRows,rows_sum,u.split.rank,u.size,(Z.d i).tgt,← (Z.d i).src]
  rw [Nat.cast_add,Nat.cast_add,A.dimension]
  ring

theorem rank :
    (Center.point (linear s (finrank ℂ u.split.flag)) ++ Center.point (Neutral.values A.rows)).length =
      U.sig.dim / 2 := by
  simp only [Center.point,List.length_append,List.length_map,linear,
    Neutral.spectrum,List.length_range,Neutral.values_length]
  rw [u.size,u.split.rank,← Neutral.rank_eq (Neutral.size_of_shift A.dimension)]
  omega

end Induced
end BMSZ.Theory.GoodIntegral
