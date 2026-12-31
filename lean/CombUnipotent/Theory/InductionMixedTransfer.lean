import CombUnipotent.Theory.InductionSmallTransfer
import CombUnipotent.Theory.DistributionTests

/-! # Recover the whole mixed Levi test from ordinary standard models in stages -/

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
variable {P : WallProduct} {s : Standards P}
    {D : LocalData} [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {G M J : Type} [Group G] [Group M]
    {e : EvaluationData s}

/-- The Levi model may already be on a common central quotient.
The only comparisons are made on evaluated Langlands standards. -/
structure MixedStandards (D : LocalData) (e : EvaluationData s) (J M G : Type)
    [Group M] [Group G] where
  linear : Basis J ℂ e.X
  p : CharacterSpace.Parabolic M G
  registered : p ∈ D.traceModels M G
  src : p.source ∈ D.characters M
  tgt : p.target ∈ D.characters G
  levi : J × P.R → Action M
  target : p.target.Block P.S
  models : ∀ i j, p.Presentation D levi target.π
    ((linear.tensorProduct P.g.irr).repr (e.ev (s.linear i) ⊗ₜ[ℂ] P.g.ev (s.good j)))
    (P.t.irr.repr (P.t.ev (s.target (s.matchAt i j).directLabel)))

namespace MixedStandards
variable (r : MixedStandards D e J M G)

def tests : Tests e r.p r.target where
  levi := (r.p.source.record r.levi).comp
    (r.linear.tensorProduct P.g.irr).repr.toLinearMap
  std i j := (r.models i j).transfer_eq r.registered r.src r.tgt

theorem source (x : J) (y : P.R) :
    r.p.source.trace (r.levi (x,y)) = r.tests.levi (r.linear x ⊗ₜ[ℂ] P.g.irr y) := by
  rw [← Basis.tensorProduct_apply]
  simp only [tests,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    Basis.repr_self,record_single]

theorem actual {x : J} {y : P.R} {V : Action G}
    (model : (r.levi (x,y),V) ∈ r.p.models) :
    r.p.target.trace V = r.target.expand (P.t.irr.repr
      (P.wall (e.first (r.linear x) ⊗ₜ[ℂ] P.g.irr y))) :=
  r.tests.actual r.registered model (r.source x y)

end MixedStandards
end Langlands

end BMSZ.Theory
