import CombUnipotent.Theory.InductionMain

/-! # Both primitive ideals in the very even quaternionic case of Construction §12.1 -/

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

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}

/-- For the positive very even quaternionic case allow a separate
chart for each primitive ideal on the same ambient group. -/
structure OrientedPair (D : LocalData) (C C' : Charts T)
    (xs : DualPart) (s : Kind) (z : Signs) : Prop where
  exceptional : Exceptional xs s
  first : Connected D (C.Unip xs s z) xs s z .I
  second : Connected D (C'.Unip xs s z) xs s z .II

namespace OrientedPair
variable {C' : Charts T} (p : OrientedPair D C C' xs s z)
include p

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem branch : Relevant xs s z .I ∧ ¬Relevant xs s z .II := by
  have hr (i : Branch) := unique_relevant (i := i) p.first.valid.1 p.first.valid.2 p.exceptional
  constructor
  · exact (hr .I).mpr rfl
  · exact mt (hr .II).mp (by decide)

omit hCharacterAction hPrimitive hClifford hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels in
theorem empty : IsEmpty (C'.Unip xs s z) :=
  p.second.empty p.second.valid.1 p.branch.2

omit hCharacterAction hPrimitive hClifford hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels in
theorem whole (a : T.A) :
    C.Belongs xs s z a ∨ C'.Belongs xs s z a ↔ C.Belongs xs s z a := by
  exact ⟨fun u ↦ u.elim id (fun v ↦ (p.empty.false ⟨a,v⟩).elim),Or.inl⟩

omit hCharacterAction hPrimitive hClifford hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels in
theorem first_identification :
    Connected D {a : T.A // C.Belongs xs s z a ∨ C'.Belongs xs s z a} xs s z .I := by
  obtain ⟨P,hP,⟨e⟩,h₁,h₂,h₃,h₄⟩ := p.first
  exact ⟨P,hP,⟨(Equiv.subtypeEquivRight p.whole).trans e⟩,h₁,h₂,h₃,h₄⟩

/-- The full union and the first packet have identical underlying
representations. -/
def classes (p : OrientedPair D C C' xs s z) :
    C.Unip xs s z ≃ {a : T.A // C.Belongs xs s z a ∨ C'.Belongs xs s z a} :=
  (Equiv.subtypeEquivRight p.whole).symm

omit hCharacterAction hPrimitive hClifford hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels in
theorem count :
    Counting.count xs s z .I =
      Nat.card {a : T.A // C.Belongs xs s z a ∨ C'.Belongs xs s z a} ∧
    Counting.count xs s z .II = 0 := by
  have := p.empty
  exact ⟨p.first_identification.count.symm,p.second.count.symm.trans (by simp)⟩

theorem induced {b : AmbientInduction D C h z L} (e : b.Tested) (k : CharacterAgreement b)
    (g : ConstructionModel D C) :
    ∃ f : L.model.U × C.Residual xs s z →
        {a : T.A // C.Belongs xs s z a ∨ C'.Belongs xs s z a},
      Function.Bijective f ∧
      (∀ a, FromLevi s b.linear a.1 (T.rep s (reduced xs s z) a.2.val) (T.rep s z (f a).val)) ∧
      ∀ a, C.Belongs xs s z a ∨ C'.Belongs xs s z a →
        UnitaryLift.Unitarizable (T.rep s z a) := by
  obtain ⟨f,hf⟩ := k.theorem_2_3 g e p.branch.1.1
  exact ⟨p.classes ∘ f,p.classes.bijective.comp hf.bijective,hf.normalized,fun a ha ↦
    hf.unitary ⟨a,(p.whole a).mp ha⟩⟩

end OrientedPair

end BMSZ.Theory
