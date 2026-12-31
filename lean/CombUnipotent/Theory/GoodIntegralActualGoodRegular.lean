import CombUnipotent.Theory.GoodIntegralActualGoodGerms
import CombUnipotent.Theory.GoodIntegralActualRegular

/-! # Application to good parameters using only single-group HC traces -/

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

variable (c : Cycles b hAtlas k w t h) (v : CharacterTests (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h))

abbrev regularInputs := regularList (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v

theorem regular_domains :
    (∀ L G : Type, ∀ [_root_.Group L] [_root_.Group G],
      (regularInputs b hAtlas k w t h c v).traceModels L G = ∅) ∧
    (regularInputs b hAtlas k w t h c v).nuclearModels = ∅ ∧
    (regularInputs b hAtlas k w t h c v).kernelProblems = ∅ ∧
    (regularInputs b hAtlas k w t h c v).topFamilies = ∅ ∧
    (regularInputs b hAtlas k w t h c v).parabolics = ∅ ∧
    (∀ S, (regularInputs b hAtlas k w t h c v).inductionFrames S = ∅) ∧
    (regularInputs b hAtlas k w t h c v).packets = (wallList b hAtlas k w).packets ∧
    (regularInputs b hAtlas k w t h c v).restrictions = (wallList b hAtlas k w).restrictions :=
  ⟨fun _ _ _ _ ↦ rfl,rfl,rfl,rfl,rfl,fun _ ↦ rfl,rfl,rfl⟩

variable [hAsymptotics : Fact (LocalData.AsymptoticsOn (regularInputs b hAtlas k w t h c v))]
  [hRegularTrace : Fact (LocalData.RegularTraceOn (regularInputs b hAtlas k w t h c v))]

include v in
theorem recoverRegular :
    Fact (LocalData.TopWavefrontOn (wallFamilies b hAtlas k w t h c)) :=
  regular_recover (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c v
    (tr := ⟨fun _ e ↦ False.elim e⟩)

variable [hRegularCharacters : Fact (LocalData.RegularCharactersOn (wallList b hAtlas k w))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (wallList b hAtlas k w))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (wallList b hAtlas k w))]
  [hClifford : Fact (LocalData.CliffordOn (wallList b hAtlas k w))]

  [hPrimitive : Fact (LocalData.PrimitiveOn (wallScope b hAtlas k w t h))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (wallScope b hAtlas k w t h))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (wallFamilies b hAtlas k w t h c))]

theorem theorem_2_1_good_regular :
    WallConclusion b hAtlas k w t h c (hTopWavefront := recoverRegular b hAtlas k w t h c v) :=
  theorem_2_1_good b hAtlas k w t h c (hTopWavefront := recoverRegular b hAtlas k w t h c v)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
