import CombUnipotent.Theory.JAMSAdaptedExistence
import CombUnipotent.Theory.JAMSColumnSkew
import CombUnipotent.AC.Annihilator

/-! # Coordinates for the defining form of a given classical group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open BMSZ.Orbit

/-- The columns have the complex dimension of the signature. -/
abbrev GroupBasis (S : ClassicalGroup) := (Fin S.sig.dim → ℂ) ≃ₗ[ℂ] S.V

/-- Identify the entire bilinear form with the prescribed JAMS Gram matrix. -/
def IsAdapted {S : ClassicalGroup} (b : GroupBasis S) : Prop :=
  ∀ x y, S.space.B (b x) (b y) =
    ((family S.sig.kind).gram S.sig.dim).toBilin' x y

/-- Conjugation on the actual defining space in the column convention. -/
def groupCoordinates {S : ClassicalGroup} (b : GroupBasis S) :
    Module.End ℂ S.V ≃ₐ[ℂ] BMSZ.Theory.Paper.JAMS.Mat S.sig.dim :=
  (b.symm.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

end BMSZ.Theory.Paper.JAMS.Family
