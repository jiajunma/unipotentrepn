import CombUnipotent.Theory.SectionSO
import CombUnipotent.Theory.DistributionWall

/-! # Transport the connected induced distribution through a topological isomorphism of full sections -/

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
variable {D : LocalData}
    [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M R S : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L} {rel : C.Unip xs s z → S → Prop}

namespace Branch

variable (d : Branch u e (R := R) rel M G)
    {x : L.model.U} {v : C.Residual xs s z} {y : R}

/-- The source trace and ordinary induction model on the connected
group. The full action and its restriction are not part of these data. -/
structure Ordinary (d : Branch u e (R := R) rel M G) (x : L.model.U) (y : R) where
  V : Action M
  Y : Action G
  cw : Y ∈ d.p.target.cw
  model : (V,Y) ∈ d.p.models
  source : d.p.source.trace V = d.tests.levi (d.pure.gl x ⊗ₜ[ℂ] P.g.irr (d.right y))

theorem by_iso (o : d.Ordinary x y) (proj : d.reading.project = LinearMap.id)
    (m : Action.Match (pull d.reading.subgroup (T.rep s z (u.ind (x,v)))) o.Y) :
    d.Model x v y := by
  refine ⟨o.V,o.Y,o.model,o.source,?_⟩
  rw [CharacterSpace.Reading.trace,proj,LinearMap.id_apply]
  exact CharacterSpace.trace_match d.hx d.reading.closed (d.reading.member _ (u.cw _)) o.cw m

omit hCharacterAdditive in
theorem direct (o : d.Ordinary x y) (proj : d.reading.project = LinearMap.id)
    (eq : pull d.reading.subgroup (T.rep s z (u.ind (x,v))) = o.Y) :
    d.Model x v y := by
  apply d.from_pull proj (V := o.V) _ o.source
  rw [eq]
  exact o.model

end Branch
end Langlands

end BMSZ.Theory
