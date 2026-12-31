import CombUnipotent.Theory.SiegelRow

/-! # Integral realization and the Pieri count on the very same classes -/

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

namespace GoodSiegel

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
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered} (m : Data b r)

open MixedParameter
open GoodSiegel.Data

namespace Row
variable {m} {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)} (v : Row m q z)

set_option maxHeartbeats 1200000 in
theorem classification : Classifies v.special v.integral := by
  cases v with
  | good k w => exact (m.classify_single k w).change (no_bad _ k.orbit k.z)
  | @mixed k f L F d p H o h t u =>
    exact (m.classify_mixed H o h t u).change (Equiv.cast (induction_labels p.fits))
  | outside k hn o w =>
    exact Data.exterior hn o w m.groups.smooth

/-- The counting procedure and the integral formula use the same
label. The determinant factor is at the good parameter. -/
theorem pieri :
    Classifies v.special (fun x ↦ v.integral (fromPieri q z x)) :=
  v.classification.change _

theorem count :
    Finite (Paper.Classes v.special) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes v.special)) := by
  obtain ⟨e,_⟩ := v.classification.1
  exact ⟨Finite.of_equiv _ e,Construction.count?_spec.mpr ⟨q,v.form,Nat.card_congr e⟩⟩

/-- For all six non-type-A families and every parity, membership
in (2.2) determines the unique integral label of the given action. -/
theorem theorem_2_1 {Y : Action (M.G s z)} (hy : v.special Y) :
    (∃! i : Induced q z, v.integral i Y) ∧ UnitaryLift.Unitarizable Y :=
  v.classification.realizes hy

theorem pieri_formula {Y : Action (M.G s z)} (hy : v.special Y) :
    ∃! i : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s),
      v.integral (fromPieri q z i) Y :=
  (v.pieri.realizes hy).1

end Row
end GoodSiegel

end BMSZ.Theory
