import CombUnipotent.Theory.DistributionTests
import CombUnipotent.Theory.DistributionCoordinates
import CombUnipotent.Theory.InductionPureLabel
import CombUnipotent.Theory.InductionLanding

/-! # Recover wall comparison from ordinary parabolic characters and restriction of individual irreducibles -/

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
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M R S : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L} {rel : C.Unip xs s z → S → Prop}

/-- Data prior to comparison with any mixed-parity induced character.
The branching formula concerns only individual irreducibles. -/
structure Branch (u : AmbientInduction D C h z L) (e : EvaluationData q)
    {R S : Type} (rel : C.Unip xs s z → S → Prop) (M G : Type) [Group M] [Group G] where
  pure : Pure u.bad e
  right : R ↪ P.R
  view : S ↪ P.S
  p : CharacterSpace.Parabolic M G
  hp : p ∈ D.traceModels M G
  hx : p.target ∈ D.characters G
  basis : p.target.Block P.S
  tests : Tests e p basis
  reading : CharacterSpace.Reading T s z p.target
  simple : ∀ a : C.Unip xs s z, ∃ w : P.S →₀ ℂ,
    reading.trace (T.rep s z a.val) = basis.expand w ∧
      ∀ i, w i = if ∃ v, rel a v ∧ view v = i then 1 else 0

namespace Branch
variable (d : Branch u e (R := R) rel M G)

def wall : CharacterWall u (R := R) rel where
  model := P
  left := d.pure.label
  first := d.pure.factor
  right := d.right
  view := d.view
  χ := d.reading.coordinates d.basis d.hx
  irreducible a i := by
    obtain ⟨w,hw,h⟩ := d.simple a
    exact (d.reading.coefficient d.basis d.hx hw i).trans (h i)

/-- An ordinary normalized induction model after restriction. In the
oriented case only the specified infinitesimal summand is retained. -/
def Model (x : L.model.U) (v : C.Residual xs s z) (y : R) : Prop :=
  ∃ V Y, (V,Y) ∈ d.p.models ∧
    d.p.source.trace V = d.tests.levi (d.pure.gl x ⊗ₜ[ℂ] P.g.irr (d.right y)) ∧
    d.reading.trace (T.rep s z (u.ind (x,v))) = d.p.target.trace Y

theorem agrees {x : L.model.U} {v : C.Residual xs s z} {y : R} (m : d.Model x v y) :
    d.wall.Agrees x v y := by
  obtain ⟨V,Y,hV,hx,hy⟩ := m
  rw [d.tests.actual d.hp hV hx,d.pure.image] at hy
  exact fun i ↦ (d.reading.coefficient d.basis d.hx hy i).symm

omit hATranslation hAFiltration hAFamilies hACartans hVogan hCharacterIndependent
  hCharacterAdditive hNormalizedTrace in
/-- No projection or separate character calculation is required if
the restricted action itself is the ordinary induction model. -/
theorem from_pull {x : L.model.U} {v : C.Residual xs s z} {y : R}
    (id : d.reading.project = LinearMap.id)
    {V : Action M}
    (hV : (V,pull d.reading.subgroup (T.rep s z (u.ind (x,v)))) ∈ d.p.models)
    (hx : d.p.source.trace V = d.tests.levi (d.pure.gl x ⊗ₜ[ℂ] P.g.irr (d.right y))) :
    d.Model x v y :=
  ⟨V,_,hV,hx,by rw [CharacterSpace.Reading.trace,id,LinearMap.id_apply]⟩

end Branch
end Langlands

end BMSZ.Theory
