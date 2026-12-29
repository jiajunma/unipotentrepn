import CombUnipotent.Theory.JAMSNativeComplexification
import CombUnipotent.Theory.JAMSCoordinatesLie
import CombUnipotent.Theory.JAMSRealPair

/-! # The real tangent inclusion and the actual column coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Analysis.OpenCell.Compact

/-- The actual tangent inclusion in the matrix convention of the paper. -/
def nativeColumn {s : Signature} {b : BasisAt s} (hb : Adapted b) :
    realLie (standardGroup_cover s) →+ (family s.kind).Lie s.dim where
  toFun x :=
    ⟨columnCoordinates b (nativeOperator (standardGroup_cover s) x),
      (coordinates_mem_lie hb _).mpr (nativeOperator_mem_real (standardGroup_cover s) x).1⟩
  map_zero' := by
    apply Subtype.ext
    change columnCoordinates b (nativeOperator (standardGroup_cover s) 0) = 0
    rw [map_zero, map_zero]
  map_add' x y := by
    apply Subtype.ext
    change columnCoordinates b (nativeOperator (standardGroup_cover s) (x + y)) =
      columnCoordinates b (nativeOperator (standardGroup_cover s) x) +
      columnCoordinates b (nativeOperator (standardGroup_cover s) y)
    rw [map_add, map_add]

/-- A single real-linear change of coordinates for all matrices, including
the images of group elements and the velocities of their paths. -/
def nativeCoordinates {s : Signature} (b : BasisAt s) :
    BMSZ.Analysis.Polar.Lie.Mat (standardGroup s).V →ₗ[ℝ]
      BMSZ.Theory.Paper.JAMS.Mat s.dim :=
  ((columnCoordinates b).toLinearMap.restrictScalars ℝ).comp
    (matrices (standardGroup s).space).symm.toLinearMap

end BMSZ.Theory.Paper.JAMS.Family
