import CombUnipotent.Theory.GoodIntegralActualGoodAt

/-! # The integral proof from the good parameter and its evaluation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (k : Parameter) (w : WallAt b hAtlas k)
    (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : Cycles b hAtlas k w t h)

variable [hRegularCharacters : Fact (LocalData.RegularCharactersOn (wallList b hAtlas k w))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (wallList b hAtlas k w))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (wallList b hAtlas k w))]
  [hClifford : Fact (LocalData.CliffordOn (wallList b hAtlas k w))]

  [hPrimitive : Fact (LocalData.PrimitiveOn (wallScope b hAtlas k w t h))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (wallScope b hAtlas k w t h))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (wallFamilies b hAtlas k w t h c))]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn (wallFamilies b hAtlas k w t h c))]

/-- Specialize to the catalog containing just the given evaluation.
It has no cycle-stage or parabolic entries. The actual painted stages
and character families are still quantified separately. -/
abbrev WallConclusion : Prop :=
  letI : Fact (LocalData.CharacterActionOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  letI : Fact (LocalData.SchmidVilonenOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  letI : Fact (LocalData.WavefrontInductionOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k

/-- Given an evaluation and, when necessary, an index two restriction,
the packet theorem applies directly to the input parameter. -/
theorem theorem_2_1_good : WallConclusion b hAtlas k w t h c := by
  let _ : Fact (LocalData.CharacterActionOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.NormalizedCenterOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.InducedSupportOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.ATranslationOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.AFiltrationOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.AFamiliesOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.ACartansOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.VoganOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.LinearModelsOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.SchmidVilonenOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.WavefrontInductionOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.CharacterIndependentOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.CharacterAdditiveOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  let _ : Fact (LocalData.NormalizedTraceOn (wallList b hAtlas k w)) := ⟨fun _ e ↦ False.elim e⟩
  exact conclusion_at (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k (at_wall b hAtlas k w)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
