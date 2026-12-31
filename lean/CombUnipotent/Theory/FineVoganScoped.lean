import CombUnipotent.Theory.FineVoganRegistration
import CombUnipotent.Theory.FinePure
import CombUnipotent.Theory.PrincipalChoice

/-! # Counting Proposition 9.3 with geometric triples and local Vogan separation -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open Orbit Construction Analysis.SectionTen.InductionStep
open Counting.Continuation Langlands FinePure
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {xs : DualPart} {s : Kind} {h : DualOrbit xs (root s)}
    {D : LocalData} [hSplitSeparation : Fact (LocalData.SplitSeparationOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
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
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {P : WallProduct} {q : Standards P}
    {M J : Type} [Group M] {r : SmallStandards D q J M G}
    {T : Tower} {C : Charts T} {L : A.Linear} {b : BadModel D h L}

/-- The geometric input to the real branch. Registration refers to the
actual triples indexed by the GL paintings. The Weyl quotient and the
function assigning labels to constituents are constructed below. -/
structure Registered (C : Charts T) (b : BadModel D h L) (r : SmallStandards D q J M G) where
  tag : L.model.U ↪ J
  ind : L.model.U → Action G
  ordinary : ∀ x, (r.linear.π (tag x),ind x) ∈ r.p.models
  packet : Set P.U
  connected : Connected D packet (BadGroup.rows xs s) (BadGroup.kind s)
    (BadGroup.sign xs s) .I
  family : ParabolicFamily D C (BadGroup.orbit h) (BadGroup.sign xs s) L
  registered : family.Registered
  unit : C.Residual (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s)
  setup : Setup r.p.target xs s
  chart : r.bad.Chart
  split : ∀ a, Split setup chart h (Equiv.cast b.source a) (ind (L.parameter a))
  triples : geometric split ∈ D.splitModels s (nb xs s)

namespace Registered
variable (u : Registered C b r)

def data : FinePure.Data C b r where
  tag := u.tag
  ind := u.ind
  ordinary := u.ordinary
  packet := u.packet
  connected := u.connected
  family := u.family
  registered := u.registered
  unit := u.unit
  setup := u.setup
  chart := u.chart
  split := u.split
  cartan := cartan s (nb xs s)
  splitCartan := rfl
  view := geometricLabel u.split
  vogan := geometric_vogan u.split (hSplitSeparation.out _ u.triples)

def sections : PureSections C b r := u.data.sections

theorem prop_9_3 (k : PureSections.Method C b q J M u.sections)
    (len : r.p.target.category.FiniteLength) :
    ∃ f : L.model.U ≃ u.packet, ∀ x,
      (u.ind x).Simple ∧ Nonempty (Action.Match (r.bad.π (f x).val) (u.ind x)) ∧
      r.transfer (Finsupp.single (u.tag x) 1) = P.b.irr (f x).val :=
  k.prop_9_3 len

end Registered

end BMSZ.Theory.FineVogan
