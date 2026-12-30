import CombUnipotent.Theory.JAMSGroupPresentation

/-! # Duflo on the original defining space -/

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS.Family
set_option maxHeartbeats 1200000

/-- The chosen Lie equivalence acts in the same defining coordinates. -/
theorem group_lie_columns (S : ClassicalGroup) (X : BMSZ.AC.matrixLie S.space) :
  (groupLieEquiv S X).val = groupCoordinates (definingBasis S) X.val := by
  exact Classical.choose_spec (restrict_to_group_lie (definingBasis S) (group_skew_iff _ (Classical.choose_spec (group_adapted_exists S)))) X

/-- The isomorphism is the specified Lie map on every generator. -/
theorem group_enveloping_gen (S : ClassicalGroup) (X : BMSZ.AC.matrixLie S.space) :
  groupEnveloping S (UniversalEnvelopingAlgebra.ι ℂ X) = UniversalEnvelopingAlgebra.ι ℂ (groupLieEquiv S X) := by
  exact extendLie_gen (groupLieEquiv S) X

/-- Duflo for any presentation of the enveloping algebra on this defining space. -/
theorem group_duflo (S : ClassicalGroup) {B : Type} [Ring B] [Algebra ℂ B] (e : B ≃ₐ[ℂ] GroupUEA S) :
  BMSZ.Theory.TypeAPacket.Duflo B := by
  exact BMSZ.Theory.TypeAPacket.matrix_duflo (family S.sig.kind) S.sig.dim (e.trans (groupEnveloping S))

end BMSZ.Theory.Paper.JAMS.Family
