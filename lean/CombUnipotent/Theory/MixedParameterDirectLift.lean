import CombUnipotent.Theory.MixedParameterLiftRead

/-! # The two inputs to normalized induction before labelling by the atlas -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Direct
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
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}

  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p)
  (v : b.Realized r) (o : Second b r f k (scope b r)) (h : OnGroup b k)
  (t : (H.matrix.family v o h).Registered)
  (m : Langlands.BlockData.Models (H.matrix.family v o h).ambient)

def lifted (x : Smaller k) : Action (M.G k.s (reduced k.xs k.s k.z)) :=
  Lift.rep (originalModel v).packet k.orbit.good (reduced k.xs k.s k.z) x

def compare (x : Smaller k) :
    Action.Match (lifted v x)
      (M.rep k.s (reduced k.xs k.s k.z) (v.label (reducedParameter k p.fits) x)) :=
  Lift.compare (originalModel v).packet k.orbit.good (reduced k.xs k.s k.z) x

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent
  hCharacterAdditive hNormalizedTrace in
theorem from_lift (x : Paints k) :
    induces k.s (d.series.action (H.input v x).1) (lifted v x.2) (H.action (H.input v x)) :=
  (H.induced v x).matching (Lift.same _) (TypeAPacket.inverse (compare (p := p) v x.2))

include t m in
theorem on_lifts :
    ∃ e : Paints k ≃ Paper.Classes (intrinsic b k),
      ∀ x, let Y := H.action (H.input v x)
        (∃ j : intrinsic b k Y, e x = Quotient.mk (Paper.iso _) ⟨Y,j⟩) ∧
        induces k.s (d.series.action (H.input v x).1) (lifted v x.2) Y ∧
        UnitaryLift.Unitarizable Y := by
  obtain ⟨e,he⟩ := H.on_paints v o h t m
  exact ⟨e,fun x ↦ ⟨(he x).1,H.from_lift v x,(he x).2.2⟩⟩

end Direct

end BMSZ.Theory.MixedParameter
