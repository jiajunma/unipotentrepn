import CombUnipotent.Theory.JAMSChangeIdentities
import CombUnipotent.Theory.JAMSStarForm
import CombUnipotent.Analysis.IntegralFockNative

/-! # Column coordinates of the native endomorphism algebra -/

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

/-- Coordinates for every endomorphism, in the same column convention as the
defining matrix action in the original special representation test. -/
def columnCoordinates {s : Signature} (b : BasisAt s) :
    Module.End ℂ (standardGroup s).V ≃ₐ[ℂ] BMSZ.Theory.Paper.JAMS.Mat s.dim :=
  (b.symm.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

end BMSZ.Theory.Paper.JAMS.Family
