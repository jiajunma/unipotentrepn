import CombUnipotent.Theory.DistributionSelected

/-! # Direct ordinary induction from a chart of irreducibles and a single source distribution -/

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
variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
    [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M R V : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}

open SmoothInduction CharacterSpace
open Orthogonal
variable {i : G →* T.G s z} {A : Stage} {w : Position C A s z}
variable {r : Sheet D (C.Residual xs s z)}
namespace BlockData

structure Ordinary (b : BlockData u e R V M i) (x : L.model.U) (y : R) where
  B : Action M
  Y : Action G
  cw : Y ∈ b.p.target.cw
  ind : (B,Y) ∈ b.p.models
  source : b.p.source.trace B = b.tests.levi (b.pure.gl x ⊗ₜ[ℂ] P.g.irr (b.right y))

/-- On this branch the ambient induction itself realizes ordinary
normalized induction, possibly after transport of coordinates. -/
structure Direct (b : BlockData u e (C.Residual xs s z) (C.Unip xs s z) M i) where
  simple : ∀ a : C.Unip xs s z,
    Action.Match (pull i (T.rep s z a.val)) (b.basis.π (b.view a))
  model : ∀ x y, b.Ordinary x y
  actual : ∀ x y, Action.Match (pull i (T.rep s z (u.ind (x,y)))) (model x y).Y

theorem Direct.cases {b : BlockData u e (C.Residual xs s z) (C.Unip xs s z) M i}
    (d : Direct b) (ht : twists (good xs s) s = 1)
    (hc : Connected D (C.Unip xs s z) xs s z .I)
    (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I) :
    TraceCases u := by
  refine .single ht hc hr (b.plain d.simple) (fun x y ↦ ?_)
  let o := d.model x y
  exact (b.plain d.simple).by_iso ⟨o.B,o.Y,o.cw,o.ind,o.source⟩ rfl (d.actual x y)

end BlockData
end Langlands

end BMSZ.Theory
