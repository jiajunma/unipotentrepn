import CombUnipotent.AC.ReesPartsOrbit
import CombUnipotent.AC.ReesPartsClosed
import CombUnipotent.AC.ReesPartsSign
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionActual

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.Analysis BMSZ.Analysis.SectionTen
open StarExact QuotientDual InductionStep
open Moment Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData) (xs : DualPart)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E] [FirstCountableTopology E]
  (π : A.G →* (E →L[ℂ] E))

/-- Genuine recognition is applied solely to the negative summand. -/
theorem central_negative_actual {w : SYD.Cycle}
    (hs : ∀ x, Continuous fun g ↦ π g x)
    (hc : Weak.covariance d (centralAction d π true))
    (hw : ranked d xs (centralAction d π true) w) :
    (Weak.actual d xs).has (centralAction d π true) w := by
  letI : IsUniformAddGroup (centralPart π true) :=
    IsUniformAddGroup.comap (centralPart π true).toAddSubgroup.subtype
  letI : CompleteSpace (centralPart π true) :=
    (central_part_closed d π true).completeSpace_coe
  letI : FirstCountableTopology (centralPart π true) :=
    Topology.IsInducing.subtypeVal.firstCountableTopology
  exact (Weak.actual_iff_ranked (d := d) (xs := xs)
    (central_negative_genuine d π) hc
    (central_orbit_continuous d π true hs)).2 hw

end BMSZ.Theory.LeviExtension
