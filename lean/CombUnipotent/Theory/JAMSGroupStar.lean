import CombUnipotent.Theory.JAMSFullModel
import CombUnipotent.Theory.JAMSFullStar

/-! # The group element inducing the Hilbert adjoint -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped ComplexOrder TensorProduct InnerProductSpace

variable {f : Family} {n : ℕ}

/-- Conjugate transpose on the full isometry group. -/
def starIsometry (g : f.fullGroup n) : f.fullGroup n :=
  ⟨⟨g.val.valᴴ, g.val.invᴴ, (conjugate_transpose_inverse g.val).1,
      (conjugate_transpose_inverse g.val).2⟩, isometry_star_mem g⟩

end BMSZ.Theory.Paper.JAMS.Family
