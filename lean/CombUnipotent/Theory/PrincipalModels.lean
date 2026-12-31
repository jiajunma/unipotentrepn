import CombUnipotent.Theory.FineTheorem
import CombUnipotent.Theory.PrincipalSupport
import CombUnipotent.Theory.DistributionExact

/-! # Pure bad induction from normalized sections and the actual split principal series -/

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

/-- The two section models. In the split case the filtration
of the quotient will be deduced from induction in stages. -/
structure PureSections (C : Charts T) (b : BadModel D h L)
    (r : SmallStandards D q J M G) where
  tag : L.model.U ↪ J
  ind : L.model.U → Action G
  ordinary : ∀ x, (r.linear.π (tag x),ind x) ∈ r.p.models
  packet : Set P.U
  connected : Connected D packet (BadGroup.rows xs s) (BadGroup.kind s)
    (BadGroup.sign xs s) .I
  family : ParabolicFamily D C (BadGroup.orbit h) (BadGroup.sign xs s) L
  registered : family.Registered
  unit : C.Residual (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s)
  compact : FineExterior.Family r.p.target
  pictures : ∀ x, FineExterior.Model (ind x) compact
  stages : (quaternionic s ∧
    r.p.target.ClosedUnderSubobjects ∧ ∀ x, ind x ∈ r.p.target.cw) ∨
    ∃ B : SplitX s (nb xs s), B ∈ D.splitCartans _ _ ∧ ∃ view : P.U → B.target,
      ∀ t, ∃ d : SplitSeries r.bad compact h (Equiv.cast b.source t) (ind (L.parameter t)),
        d.Vogan B view

namespace PureSections
variable (a : PureSections C b r)

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan in
theorem expansion (x : L.model.U) :
    r.p.target.trace (a.ind x) = r.bad.expand
      (P.b.irr.repr (r.transfer (Finsupp.single (a.tag x) 1))) := by
  rw [← r.first_eq,r.linear.single,one_smul,
    Parabolic.transfer_trace r.registered (a.ordinary x)]

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut
  hCharacterIndependent hCharacterAdditive hNormalizedTrace in
/-- The quotient in induction by stages belongs to the given block,
independently of the existence of a composition series. -/
theorem member (x : L.model.U) : a.ind x ∈ r.p.target.cw := by
  rcases a.stages with ⟨_,_,hx⟩|⟨B,_,v,hv⟩
  · exact hx x
  obtain ⟨t,rfl⟩ := (A.Linear.thm_2_12 b.member).2 x
  obtain ⟨d,_⟩ := hv t
  obtain ⟨_,⟨e⟩⟩ := d.stages.quotient.sequence
  exact d.chart.cw (d.chart.exact e d.inBlock).2

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
theorem series (len : r.p.target.category.FiniteLength) (x : L.model.U) : ∃ w, r.p.target.Filtration r.bad.π (a.ind x) w := by
  rcases a.stages with ⟨_,hc,hx⟩|⟨B,_,v,hv⟩
  · obtain ⟨w,hw,_⟩ := r.bad.of_expansion r.tgt hc (len _ (hx x)) (hx x) (a.expansion x)
    exact ⟨w,hw⟩
  obtain ⟨t,rfl⟩ := (A.Linear.thm_2_12 b.member).2 x
  obtain ⟨d,_⟩ := hv t
  exact d.quotient_series len

end PureSections

/-- Compare both realizations, first on the irreducible packet of
the full group and then on individual induced actions. -/
structure PureModels (C : Charts T) (b : BadModel D h L)
    (r : SmallStandards D q J M G) extends PureSections C b r where
  read : Reading T (BadGroup.kind s) (BadGroup.sign xs s) r.p.target
  restricts : read.Restricts r.bad packet C (BadGroup.rows xs s)
  compare : ∀ x, read.trace (T.rep _ _ (family.ind (x,unit))) = r.p.target.trace (ind x)

namespace PureModels
variable (a : PureModels C b r)

omit hRegularCharacters hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans
  hVogan hNormalizedTrace in
theorem support (x : L.model.U) {m : P.U →₀ ℕ}
    (hm : r.p.target.Filtration r.bad.π (a.ind x) m) :
    ∀ i ∈ m.support, i ∈ a.packet :=
  a.read.support_of_sections r.bad a.packet r.tgt a.family a.registered (x,a.unit)
    a.restricts (a.compare x) hm

def induction (len : r.p.target.category.FiniteLength) : PureInduction b r where
  tag := a.tag
  ind := a.ind
  ordinary := a.ordinary
  packet := a.packet
  connected := a.connected
  series x := by
    obtain ⟨w,hw⟩ := a.series len x
    exact ⟨w,hw,a.support x hw⟩
  compact := a.compact
  pictures := a.pictures
  principal := by
    rcases a.stages with ⟨hq,_⟩|⟨B,hB,v,hv⟩
    · exact Or.inl hq
    refine Or.inr ⟨B,hB,v,fun t ↦ ?_⟩
    obtain ⟨d,hd⟩ := hv t
    exact ⟨d.comparison len,d.fine len hd⟩

theorem prop_9_3 (len : r.p.target.category.FiniteLength) :
    ∃ f : L.model.U ≃ a.packet, ∀ x,
      (a.ind x).Simple ∧ Nonempty (Action.Match (r.bad.π (f x).val) (a.ind x)) ∧
      r.transfer (Finsupp.single (a.tag x) 1) = P.b.irr (f x).val :=
  (a.induction len).prop_9_3

end PureModels
end Langlands

end BMSZ.Theory
