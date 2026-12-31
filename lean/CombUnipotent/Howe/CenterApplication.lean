import CombUnipotent.Howe.CenterNormalized
import CombUnipotent.Howe.CombinedApplication

/-!
# The integral theorem after central transfer

On a real atlas the normalized single-group Cartan convention suffices
for both weak derivatives at all walls. The registry retains its full
list of rows for the history comparison.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open OscillatorChoice (SmoothAtlas real_weak)
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (a : SmoothAtlas b) (k : Parameter) (w : WallAt b a k) (t : LieModels b)
  (c : Cycles b a k w t (real_weak b a))

theorem normalized_wall :
    NormalizedModels (onWall b a k w) (differential b a k w t) :=
  models_normalized _ _

theorem wall_transfer :
    Transfers (inputs b a k w t (real_weak b a) c) :=
  normalized_transfer (onWall b a k w) a (differential b a k w t)
    (weak b a k w (real_weak b a)) c

variable [hRegularCharacters : Fact (LocalData.RegularCharactersOn (wallList b a k w))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (wallList b a k w))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (wallList b a k w))]
  [hClifford : Fact (LocalData.CliffordOn (wallList b a k w))]
  [p : Fact (LocalData.CharacterIndependentOn (principalList (onWall b a k w)))]
  [hPrimitive : Fact (LocalData.PrimitiveOn (wallScope b a k w t (real_weak b a)))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (wallScope b a k w t (real_weak b a)))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (wallFamilies b a k w t (real_weak b a) c))]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn (wallFamilies b a k w t (real_weak b a) c))]

theorem theorem_2_1_good_normalized :
    WallConclusion b a k w t (real_weak b a) c :=
  theorem_2_1_good_real b a k w t c

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
