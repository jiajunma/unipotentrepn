import CombUnipotent.Theory.GoodIntegralActualGood
import CombUnipotent.Theory.GoodIntegralActualGerms

/-! # From the ordinary character expansions to the good parameter -/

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

abbrev Tests := TestsAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h)

variable (c : Cycles b hAtlas k w t h) (v : Tests b hAtlas k w t h)

abbrev hcInputs := hcList (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v

theorem hc_domains :
    (hcInputs b hAtlas k w t h c v).topFamilies = ∅ ∧
    (hcInputs b hAtlas k w t h c v).parabolics = ∅ ∧
    (∀ S, (hcInputs b hAtlas k w t h c v).inductionFrames S = ∅) ∧
    (hcInputs b hAtlas k w t h c v).packets = (wallList b hAtlas k w).packets ∧
    (hcInputs b hAtlas k w t h c v).restrictions = (wallList b hAtlas k w).restrictions :=
  ⟨rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

variable [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn (hcInputs b hAtlas k w t h c v))]
  [hAsymptotics : Fact (LocalData.AsymptoticsOn (hcInputs b hAtlas k w t h c v))]

include v in
theorem recover :
    Fact (LocalData.TopWavefrontOn (wallFamilies b hAtlas k w t h c)) :=
  hc_recover (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v

variable [hRegularCharacters : Fact (LocalData.RegularCharactersOn (wallList b hAtlas k w))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (wallList b hAtlas k w))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (wallList b hAtlas k w))]
  [hClifford : Fact (LocalData.CliffordOn (wallList b hAtlas k w))]

  [hPrimitive : Fact (LocalData.PrimitiveOn (wallScope b hAtlas k w t h))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (wallScope b hAtlas k w t h))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (wallFamilies b hAtlas k w t h c))]

theorem theorem_2_1_good_HC :
    WallConclusion b hAtlas k w t h c (hTopWavefront := recover b hAtlas k w t h c v) :=
  theorem_2_1_good b hAtlas k w t h c (hTopWavefront := recover b hAtlas k w t h c v)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
