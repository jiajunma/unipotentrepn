import CombUnipotent.Theory.PrincipalHalf
import CombUnipotent.Theory.PrincipalDirect

/-! # The first transfer from the one-coset or two-flag restriction -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation

namespace Langlands
variable {D : LocalData} [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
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
open Orthogonal
open SmoothInduction
local notation "alt" => BadGroup.kind s
local notation "sig" => BadGroup.sign xs s
local notation "brows" => BadGroup.rows xs s

namespace BadGroup

theorem two (h : DualOrbit xs (root s)) (hs : s = .C ∨ s = .D)
    (hn : bad xs s ≠ []) : TwoOrbits brows alt := by
  refine ⟨by rcases hs with rfl|rfl <;> rfl,?_,(blocks h).1⟩
  intro e
  have := (blocks h).2
  rw [e] at this
  exact hn this.symm

end BadGroup

namespace PureSections

/-- The orthogonal choice uses only the odd component, flag geometry,
and a summand in the specified Pfaffian block. -/
inductive Method (C : Charts T) (b : BadModel D h L) (q : Standards P)
    (J M : Type) [Group M] : {G : Type} → [Group G] →
    {r : SmallStandards D q J M G} → PureSections C b r → Prop where
  | direct {G : Type} [Group G] {r : SmallStandards D q J M G}
      {a : PureSections C b r} (k : Direct a) : Method C b q J M a
  | half {S : Stage} {r : SmallStandards D q J M (SpecialGroup S)}
      {a : PureSections C b r} {v : Position C S alt sig} (k : Half v a)
      (hs : s = .C ∨ s = .D) (hn : bad xs s ≠ []) : Method C b q J M a

variable {a : PureSections C b r} (k : Method C b q J M a)

namespace Method
variable (len : r.p.target.category.FiniteLength)
include k len

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
theorem realizes : ∃ m : PureModels C b r, m.toPureSections = a := by
  cases k with
  | direct d => exact ⟨a.direct d len,rfl⟩
  | half d hs hn => exact ⟨d.models len (BadGroup.two h hs hn),rfl⟩

def models : PureModels C b r := (k.realizes len).choose

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
theorem source : (k.models len).toPureSections = a := (k.realizes len).choose_spec

def pure : Pure b r.small.extend := ((k.models len).induction len).pure

theorem basis (x : L.model.U) : (k.pure len).gl x = Finsupp.single (a.tag x) 1 := by
  change Finsupp.single ((k.models len).toPureSections.tag x) (1 : ℂ) = _
  rw [k.source len]

theorem prop_9_3 :
    ∃ f : L.model.U ≃ a.packet, ∀ x,
      (a.ind x).Simple ∧ Nonempty (Action.Match (r.bad.π (f x).val) (a.ind x)) ∧
      r.transfer (Finsupp.single (a.tag x) 1) = P.b.irr (f x).val := by
  obtain ⟨m,rfl⟩ := k.realizes len
  exact m.prop_9_3 len

end Method
end PureSections
end Langlands

end BMSZ.Theory
