import CombUnipotent.JInduction.JVermaRestrict
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open BMSZ.Counting.JInduction Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The Weyl element sends the pure input to the pure transformed weight. -/
theorem verma_power_translate (R : B.Roots) (d : ℕ) (w : R.weyl) (ν : B.Weight) : R.symmetric d w (homogeneousInput d ν) = homogeneousInput d (w.val ν) := by
  apply Subtype.ext
  rw [verma_restricted_action R d w]
  simpa only [homogeneousInput] using R.on_power w ν d

end BMSZ.Counting.Continuation.AV.Standards
