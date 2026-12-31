import CombUnipotent.Theory.ActionMatch
import CombUnipotent.Theory.FineInduction
import CombUnipotent.Theory.TypeAPacketAtlas

/-! # Counting Proposition 9.3 for ordinary inductions by the compact multiplicity argument -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation
open scoped TensorProduct

namespace Langlands
variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {b : BadModel D h L} {I : Type} {w : L.model.U → I →₀ ℕ}
    {G M J : Type} [Group G] [Group M]
    {r : SmallStandards D q J M G}
open CharacterSpace

namespace PureInduction
variable (a : PureInduction b r)

/-- The bijection is onto the given connected packet, prior to any
count of mixed representations. -/
def classes : L.model.U ≃ a.packet :=
  Equiv.ofBijective a.detector.hit a.detector.bijective

omit hNormalizedTrace in
theorem identified (x : L.model.U) :
    Nonempty (Action.Match (r.bad.π (a.classes x).val) (a.ind x)) :=
  (a.filtration x).matched (a.detector.single x)

omit hNormalizedTrace in
theorem irreducible (x : L.model.U) : (a.ind x).Simple :=
  TypeAPacket.matched_simple (a.identified x).some (r.bad.simple _)

theorem prop_9_3 :
    ∃ f : L.model.U ≃ a.packet, ∀ x,
      (a.ind x).Simple ∧ Nonempty (Action.Match (r.bad.π (f x).val) (a.ind x)) ∧
      r.transfer (Finsupp.single (a.tag x) 1) = P.b.irr (f x).val :=
  ⟨a.classes,fun x ↦ ⟨a.irreducible x,a.identified x,a.pure.image x⟩⟩

omit hNormalizedTrace in
theorem located (x : L.model.U) (j : P.U) :
    Nonempty (Action.Match (r.bad.π j) (a.ind x)) ↔ j = (a.classes x).val := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.symm ▸ a.identified x⟩
  let m := h.some.trans (a.identified x).some.symm
  exact r.bad.separate _ _ (GoodTower.equivalence m) m.intertwines

end PureInduction
end Langlands

end BMSZ.Theory
