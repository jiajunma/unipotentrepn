import CombUnipotent.Theory.SiegelClassification

/-! # The mixed and excluded signatures with their integral graphs -/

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
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r)

open MixedParameter MeasureTheory

variable {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F}
  {p : Flag (enlarged b) k} (H : Direct (enlarged b) r f k d p)
  (x : Paints k) {Y : Action (M.G k.s k.z)}

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hATranslation hAFiltration
  hAFamilies hACartans hVogan hLinearModels hCharacterIndependent hCharacterAdditive
  hNormalizedTrace hSmoothVectors in
theorem exterior {k : Key} {f : Key → Bool}
    (hn : ¬Fits k.xs k.s k.z)
    (o : Second b r f k (MixedParameter.scope b r))
    (w : Boundary (MixedParameter.scope b r) k
      ((MixedParameter.charts b r f).Unip k.xs k.s k.z)) (a : b.Categories) :
    Classifies (intrinsic b k) (fun (_ : Induced k.orbit k.z) _ ↦ False) := by
  have : IsEmpty (Induced k.orbit k.z) := by
    rw [Induced,ite_eq_right hn]
    infer_instance
  have h := (w.missing hn).1
  have : IsEmpty (Paper.Classes (intrinsic b k)) :=
    ⟨fun q ↦ h.false ((MixedParameter.equivalence b r f k (Catalog.category r a) o).symm q)⟩
  exact ⟨⟨Equiv.equivOfIsEmpty _ _,fun i ↦ isEmptyElim i⟩,fun i ↦ isEmptyElim i⟩

variable (o : Second (enlarged b) r f k
    (MixedParameter.scope (enlarged b) r))
  (h : OnGroup (enlarged b) k)
  (t : (H.matrix.family m.realized o h).Registered)
  (u : Langlands.BlockData.Models (H.matrix.family m.realized o h).ambient)
include t u

set_option maxHeartbeats 1200000 in
theorem classify_mixed : Classifies (intrinsic b k) (m.InducedHaar H) := by
  obtain ⟨e,he⟩ := m.integral_classes H o h t u
  refine ⟨⟨e,?_⟩,fun i _ ↦ m.from_haar H i⟩
  intro i Z hz
  obtain ⟨j,hj,_⟩ := he i
  rw [hj,m.induced_iff H i hz.2.1,← H.pair_eq m.realized i]
  exact ⟨fun a ↦ Quotient.exact a,fun a ↦ Quotient.sound a⟩

end GoodSiegel.Data

end BMSZ.Theory
