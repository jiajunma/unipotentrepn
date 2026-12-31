import CombUnipotent.Howe.Combined
import CombUnipotent.Howe.ChartCategory
import CombUnipotent.Theory.GoodIntegralActualGood

/-!
# The good parameter theorem with the Howe fields discharged

On a real catalog with the native smooth categories the existing
combined scope suffices for the pair, joint and transfer arguments.
Both the preliminary scope and the conclusion use the same group charts.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open OscillatorChoice (SmoothAtlas real_weak)
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (a : SmoothAtlas b) (k : Parameter) (w : WallAt b a k) (t : LieModels b)
  (c : Cycles b a k w t (real_weak b a))

variable [hRegularCharacters : Fact (LocalData.RegularCharactersOn (wallList b a k w))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (wallList b a k w))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (wallList b a k w))]
  [hClifford : Fact (LocalData.CliffordOn (wallList b a k w))]
  [p : Fact (LocalData.CharacterIndependentOn (principalList (onWall b a k w)))]
  [hPrimitive : Fact (LocalData.PrimitiveOn (wallScope b a k w t (real_weak b a)))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (wallScope b a k w t (real_weak b a)))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (wallFamilies b a k w t (real_weak b a) c))]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn (wallFamilies b a k w t (real_weak b a) c))]

theorem theorem_2_1_good_real :
    WallConclusion b a k w t (real_weak b a) c :=
  theorem_2_1_good b a k w t (real_weak b a) c

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
