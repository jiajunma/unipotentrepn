import CombUnipotent.Theory.JAMSColumnCoordinates

/-! # The adapted coordinates and the native defining action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit
open BMSZ.Analysis.Polar.Lie
open scoped Matrix.Norms.Operator

theorem columnCoordinates_apply {s : Signature} (b : BasisAt s) (A : Module.End ℂ (standardGroup
    s).V) :
    columnCoordinates b A = LinearMap.toMatrix' (columnOperator b A) := by
  rfl

theorem columnOperator_eval {s : Signature} (b : BasisAt s) (A : Module.End ℂ (standardGroup s).V)
    (x : Fin s.dim → ℂ) :
    b (columnOperator b A x) = A (b x) := by
  simp [columnOperator]

theorem coordinates_represent {s : Signature} (b : BasisAt s) (g : (standardGroup s).G) :
    columnCoordinates b ((matrices (standardGroup s).space).symm ((standardGroup
      s).native.represent g)) = classicalMatrix b g := by
  rw [classicalMatrix_columns]
  exact congrArg (fun A : Module.End ℂ (standardGroup s).V ↦ columnCoordinates b A)
    ((matrices (standardGroup s).space).symm_apply_apply
      ((standardGroup s).native.defining.data.rep g).val.toLinearMap)

end BMSZ.Theory.Paper.JAMS.Family
