import CombUnipotent.Theory.GoodSiegelData
import CombUnipotent.Theory.GoodIntegralApplication
import CombUnipotent.Theory.ActualIntegralPacket

/-! # The fixed-group integral on the exact sequence of rows used to construct its label -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace GoodSiegel.Data

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r) (k : Parameter)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
set_option maxHeartbeats 1500000 in
/-- An isomorphism of representations suffices. The plan, the predicted
cycle, the row selected by the label and the final determinant exponent
are taken from the registered construction itself. -/
theorem representative {Y : Action (M.G k.s k.z)} (t : Labels k.xs k.s k.z)
    (e : Action.Match (M.rep k.s k.z (label k m.parabolic t)) Y) :
    ∃ W : Actual (b.position k r) k.orbit t (label k m.parabolic t) Y,
      W.plan = m.parabolic.registered.plan ∧ Computed W := by
  let g := m.parabolic.packetModel.packet
  obtain ⟨R,hp,he⟩ := at_cycle g k.orbit k.z t
  let W : Actual (b.position k r) k.orbit t (label k m.parabolic t) Y :=
    ⟨m.parabolic.registered.plan,R,hp,he,(g.theorem_3_16_a k.orbit k.z t).cycle,e⟩
  exact ⟨W,rfl,W.computed⟩

set_option maxHeartbeats 1200000 in
theorem fixed (w : b.Wall r k) {Y : Action (M.G k.s k.z)} (hy : b.Special r k Y) :
    ∃! t : Labels k.xs k.s k.z,
      ∃ W : Actual (b.position k r) k.orbit t (label k m.parabolic t) Y,
        W.plan = m.parabolic.registered.plan ∧ Computed W := by
  obtain ⟨t,⟨W⟩,hu⟩ := GoodIntegral.special k m.parabolic w hy
  exact ⟨t,m.representative k t W.iso,fun t' ht ↦ hu t' ⟨ht.choose⟩⟩

end GoodSiegel.Data

end BMSZ.Theory
