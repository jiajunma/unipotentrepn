import CombUnipotent.Theory.JAMSUnitaryKernel
import CombUnipotent.Theory.GoodOscillatorChart

/-! # The real skew submodule for the two unitary projections -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

/-- The real subspace before reindexing the two signature blocks.
The same equation applies on both sheets of the determinant cover. -/
def unitaryTangent (g : GroupLabel) : Submodule ℝ (Sq g) where
  carrier := {A | formSkew g A}
  zero_mem' := by
    change formSkew g 0
    simp [formSkew]
  add_mem' := fun ha hb ↦ unitary_skew_add ha hb
  smul_mem' := fun t _ ha ↦ skew_real_smul ha t

end BMSZ.Theory.Paper.JAMS.Family
