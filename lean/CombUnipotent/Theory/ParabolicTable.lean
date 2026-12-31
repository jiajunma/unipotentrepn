import CombUnipotent.Theory.ParabolicConclusion

/-! # From a registered parabolic family to the main theorem -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {D : LocalData} [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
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
  [hTopCells : Fact (LocalData.TopCellsOn D)] [hLands : Fact (LocalData.LandsOn D)]
  [hBarbasch : Fact (LocalData.BarbaschOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}

/-- A sufficient input at the level of actual parabolic sections.
Only the mixed case uses such sections. The remaining character
comparison is imposed in the ambient space. -/
structure ParabolicInput (D : LocalData) [Fact (LocalData.CliffordOn D)] (C : Charts T)
    (h : DualOrbit xs (root s)) (z : Signs) : Prop where
  outside : ¬Fits xs s z → Whole D (C.Unip xs s z) xs s z
  pure : Fits xs s z → OrbitInput xs (root s) → Full D (C.Unip xs s z) xs s z
  mixed : Fits xs s z → ¬OrbitInput xs (root s) →
    ∃ (L : A.Linear) (b : ParabolicFamily D C h z L), b.Registered ∧ CharacterAgreement b.ambient

namespace ParabolicInput
variable (g : ConstructionModel D C) (m : ParabolicInput D C h z)
include m

omit hUnitaryFair hCharacterAction hPrimitive hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hTopCells hLands hBarbasch
  in
theorem ambient : AmbientInput D C h z := by
  refine ⟨m.outside,m.pure,?_⟩
  intro hf hn
  obtain ⟨L,b,d,k⟩ := m.mixed hf hn
  exact ⟨L,b.ambient,b.tested d,k⟩

include g

omit hUnitaryFair hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hTopCells
  hLands hBarbasch in
theorem table : Table21 D (.other C xs s z) (Construction.count? xs s z) :=
  m.ambient.table g

omit hUnitaryFair hTopCells hLands hBarbasch in
theorem classification :
    Nonempty (Induced h z ≃ C.Unip xs s z) ∧
    Construction.count? xs s z = some (Nat.card (C.Unip xs s z)) ∧ C.Unitarity xs s z :=
  m.ambient.classification g

theorem form (a : C.Unip xs s z) :
    ∃ Q : Hermitian (T.rep s z a.val).V,
      Continuous (fun u : (T.rep s z a.val).V × (T.rep s z a.val).V ↦ Q.B u.1 u.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ (k : T.G s z) x y,
        Q.B ((T.rep s z a.val).act k x) ((T.rep s z a.val).act k y) = Q.B x y :=
  theorem_2_1 (m.table g) a

end ParabolicInput

end BMSZ.Theory
