import CombUnipotent.Theory.PrincipalChoice
import CombUnipotent.Theory.InductionMixedTransfer
import CombUnipotent.Theory.ParabolicPaper

/-! # Recover both character tests and the Levi coordinates from ordinary inductions -/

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
open scoped TensorProduct
open SmoothInduction Orthogonal
variable {u : AmbientInduction D C h z L} {T' : Tower} {C' : Charts T'}
    {R V N H : Type} [Group N] [Group H] {i : H →* T.G s z}

/-- Use the same linear basis in the first and in the mixed induction.
Here the models on standard families may be virtual. The last two
fields specify the actual inductions separately. -/
structure StandardSections (u : AmbientInduction D C h z L)
    (a : PureSections C' u.bad r) (R V N : Type) [Group N] (i : H →* T.G s z) where
  method : PureSections.Method C' u.bad q J M a
  mixed : MixedStandards D r.small.extend J N H
  coordinates : ∀ j, mixed.linear j = Finsupp.single j 1
  right : R ↪ P.R
  view : V ↪ P.S
  member : ∀ y ∈ T.cw s z, pull i (T.rep s z y) ∈ mixed.p.target.cw
  closed : mixed.p.target.ClosedUnderSubobjects
  ind : L.model.U → R → Action H
  cw : ∀ x y, ind x y ∈ mixed.p.target.cw
  ordinary : ∀ x y, (mixed.levi (a.tag x,right y),ind x y) ∈ mixed.p.models

namespace StandardSections
variable {a : PureSections C' u.bad r} (c : StandardSections u a R V N i)

def blocks (len : r.p.target.category.FiniteLength) : BlockData u r.small.extend R V N i where
  pure := c.method.pure len
  right := c.right
  view := c.view
  p := c.mixed.p
  hp := c.mixed.registered
  hx := c.mixed.tgt
  basis := c.mixed.target
  tests := c.mixed.tests
  member := c.member
  closed := c.closed

theorem linear (len : r.p.target.category.FiniteLength) (x : L.model.U) : c.mixed.linear (a.tag x) = (c.blocks len).pure.gl x :=
  (c.coordinates _).trans (c.method.basis len x).symm

def model (len : r.p.target.category.FiniteLength) (x : L.model.U) (y : R) : (c.blocks len).Ordinary x y where
  B := c.mixed.levi (a.tag x,c.right y)
  Y := c.ind x y
  cw := c.cw x y
  ind := c.ordinary x y
  source := by
    have h := c.mixed.source (a.tag x) (c.right y)
    rw [c.linear len] at h
    exact h

/-- The equality in the entire ordinary block, including coordinates
outside the proposed packet. -/
theorem character (len : r.p.target.category.FiniteLength) (x : L.model.U) (y : R) :
    c.mixed.p.target.trace (c.ind x y) = c.mixed.target.expand
      (P.t.irr.repr (P.wall (P.b.irr ((c.blocks len).pure.label x) ⊗ₜ[ℂ] P.g.irr (c.right y)))) := by
  have e := c.mixed.actual (c.ordinary x y)
  rw [c.linear len,(c.blocks len).pure.image] at e
  exact e

end StandardSections
end Langlands

end BMSZ.Theory
