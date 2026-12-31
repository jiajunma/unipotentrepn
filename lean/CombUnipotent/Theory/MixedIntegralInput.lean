import CombUnipotent.Theory.MixedIntegralMeasured
import CombUnipotent.Theory.GoodIntegralFixedAt

/-! # The measured mixed parameter on the prescribed real form -/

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

namespace GoodIntegral.Actual.MixedRows
open GoodSiegel GoodSiegel.Data MixedParameter

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered} (m : GoodSiegel.Data b r)
  (k : Key)

/-- Data for normalized induction at one mixed parameter. Neither
irreducibility nor the unitarity of the induced action is supplied. -/
structure Input where
  choice : Key → Bool
  linear : A.Linear
  family : TypeAPacket.Linear.Family linear
  segment : Segment.Data family
  flag : MixedParameter.Flag (enlarged b) k
  principal : Direct (enlarged b) r choice k segment flag
  second : Second (enlarged b) r choice k
    (MixedParameter.scope (enlarged b) r)
  group : OnGroup (enlarged b) k
  frames : (principal.matrix.family m.realized second group).Registered
  standard : Langlands.BlockData.Models (principal.matrix.family m.realized second group).ambient

abbrev IndexAt := Pieri.Indices k.orbit k.z .I × Fin (twists (good k.xs k.s) k.s)

namespace Input
variable {m k} (d : Input m k)

def painting : IndexAt k ≃ Paints k :=
  (fromPieri k.orbit k.z).trans (Equiv.cast (induction_labels d.flag.fits))

def row : GoodSiegel.Row m k.orbit k.z :=
  .mixed k d.principal d.second d.group d.frames d.standard

def Realizes (i : IndexAt k) (Y : Action (M.G k.s k.z)) : Prop :=
  m.MeasuredInduction d.principal (d.painting i) Y

set_option maxHeartbeats 1300000 in
theorem realizes_iff (i : IndexAt k) (Y : Action (M.G k.s k.z)) :
    d.Realizes i Y ↔ IntegralAt d.row m.parabolic.registered.plan
      (fromPieri k.orbit k.z i) Y := by
  rw [integral_at_iff]
  exact (m.measured_iff d.principal (d.painting i)).trans
    ⟨fun h ↦ ⟨rfl,h⟩,And.right⟩

end Input
end GoodIntegral.Actual.MixedRows
end BMSZ.Theory
