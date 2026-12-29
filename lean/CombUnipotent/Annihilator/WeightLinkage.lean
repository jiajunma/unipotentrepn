import CombUnipotent.Annihilator.NegativeSpan
import CombUnipotent.Annihilator.WeightOrder
import CombUnipotent.Annihilator.Multiplicities

/-! # Linkage modulo the root lattice from negative generation -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}

namespace Standards
variable {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem linkage_of_lowered (h : R.Lowered) : Z.Linkage := by
  intro ν μ he
  obtain ⟨m,hm⟩ := Z.label_le h ν μ he
  rw [← neg_sub,hm]
  exact R.rootLattice.neg_mem (R.total_lattice m)

theorem linkage : Z.Linkage := Z.linkage_of_lowered R.lowered

end Standards
end BMSZ.Counting.Continuation.AV
