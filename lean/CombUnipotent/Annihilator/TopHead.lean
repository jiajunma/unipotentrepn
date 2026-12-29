import CombUnipotent.Annihilator.AllWeights
import CombUnipotent.Annihilator.FirstFactor

/-! # The diagonal count in every Verma composition series
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem head_count (ν : B.Weight) :
    (Z.factors ν).count (Z.label ν) = 1 := by
  obtain ⟨s, hs, hn⟩ := Z.first_factor R.lowered R.positive_cartan Z.label_surjective ν
  rw [hs.count_eq (Z.label ν)]
  simp [List.count_eq_zero_of_not_mem hn]

end BMSZ.Counting.Continuation.AV.Standards
