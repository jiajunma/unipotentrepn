import CombUnipotent.Annihilator.TopRegular
import CombUnipotent.Annihilator.CentreReduction

/-! # The highest column for all regular dominant weights
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem top_column : Z.TopColumn :=
  Z.top_column_of_centre R.centre_theorem

end BMSZ.Counting.Continuation.AV.Standards
