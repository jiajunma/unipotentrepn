import CombUnipotent.Theory.JAMSGroupLie
import CombUnipotent.Theory.JAMSLinearModel
import CombUnipotent.Theory.JAMSProjected
import CombUnipotent.Theory.DufloMatrix

/-! # The enveloping algebra of the actual defining space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open BMSZ.Orbit

/-- Complexification on the original vector space. -/
abbrev GroupUEA (S : ClassicalGroup) :=
  UniversalEnvelopingAlgebra ℂ (BMSZ.AC.matrixLie S.space)

/-- Choose coordinates once on this defining space, before any character or orbit. -/
def definingBasis (S : ClassicalGroup) : GroupBasis S :=
  Classical.choose (group_adapted_exists S)

/-- The matrix change restricted to the infinitesimal isometries. -/
def groupLieEquiv (S : ClassicalGroup) :
    BMSZ.AC.matrixLie S.space ≃ₗ⁅ℂ⁆ (family S.sig.kind).Lie S.sig.dim :=
  Classical.choose (restrict_to_group_lie (definingBasis S)
    (group_skew_iff _ (Classical.choose_spec (group_adapted_exists S))))

/-- Extend the Lie isomorphism through the two enveloping algebras. -/
def groupEnveloping (S : ClassicalGroup) :
    GroupUEA S ≃ₐ[ℂ] (family S.sig.kind).U S.sig.dim :=
  envelopingEquiv (groupLieEquiv S)

end BMSZ.Theory.Paper.JAMS.Family
