import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Theory.GoodOscillatorTangentMatrix
import CombUnipotent.Analysis.CartanLieDimension

/-! # The real tangent on the original defining representation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.GoodOscillator BMSZ.Analysis.Polar.Lie
open scoped ComplexConjugate Matrix.Norms.Operator

/-- Return from the polar tangent matrices to endomorphisms of the original
defining space. The real structure is the one on this space. -/
def nativeOperator {S : ClassicalGroup} (a : S.CoverData) :
    realLie a →+ Module.End ℂ S.V where
  toFun X := (matrices S.space).symm X.val
  map_zero' := map_zero (matrices S.space).symm
  map_add' X Y := map_add (matrices S.space).symm X.val Y.val

end BMSZ.Theory.Paper.JAMS.Family
