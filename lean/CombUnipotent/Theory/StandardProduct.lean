import CombUnipotent.Theory.StandardCoordinates
import CombUnipotent.Theory.StandardModels

/-! # Put the mixed induction over the canonical basis of the linear factor -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation Module CharacterSpace
open scoped TensorProduct
namespace Langlands
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {P : WallProduct} {q : Standards P}
    {G M J N H : Type} [Group G] [Group M] [Group N] [Group H]
    {r : SmallStandards D q J M G}

/-- The coefficient of each tensor of linear and residual simple
characters in a pair of evaluated standards. -/
def sourceRow (r : SmallStandards D q J M G) (i : q.I) (j : q.J) :
    J × P.R →₀ ℂ :=
  ((Finsupp.basisSingleOne (R := ℂ) (ι := J)).tensorProduct P.g.irr).repr
    (r.ev (q.linear i) ⊗ₜ[ℂ] P.g.ev (q.good j))

omit hCharacterIndependent hCharacterAdditive hNormalizedTrace in
theorem sourceRow_apply (r : SmallStandards D q J M G)
    (i : q.I) (j : q.J) (x : J) (y : P.R) :
    sourceRow r i j (x,y) =
      r.ev (q.linear i) x * P.g.irr.repr (P.g.ev (q.good j)) y := by
  rw [sourceRow,Basis.tensorProduct_repr_tmul_apply]
  exact mul_comm _ _

/-- Only the presentations on the regular standard generators are
needed. The basis on the first factor is fixed by its actual labels. -/
structure OrdinaryStandards (r : SmallStandards D q J M G)
    (N H : Type) [Group N] [Group H] where
  p : CharacterSpace.Parabolic N H
  registered : p ∈ D.traceModels N H
  src : p.source ∈ D.characters N
  tgt : p.target ∈ D.characters H
  levi : J × P.R → Action N
  target : p.target.Block P.S
  models : ∀ i j, p.Presentation D levi target.π (sourceRow r i j)
    (P.t.irr.repr (P.t.ev (q.target (q.matchAt i j).directLabel)))

namespace OrdinaryStandards
variable (a : OrdinaryStandards r N H)

def mixed : MixedStandards D r.small.extend J N H where
  linear := Finsupp.basisSingleOne (R := ℂ) (ι := J)
  p := a.p
  registered := a.registered
  src := a.src
  tgt := a.tgt
  levi := a.levi
  target := a.target
  models := a.models

theorem coordinates (j : J) : a.mixed.linear j = Finsupp.single j 1 := rfl

end OrdinaryStandards
end Langlands

end BMSZ.Theory
