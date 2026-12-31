import CombUnipotent.Theory.ParabolicDirect

/-! # The half-dimensional case with the intrinsic projector on the actual restricted block -/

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
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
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

open FinalTwist

def fullDet (w : Position C A s z) : T.G s z →* ℂ :=
  (determinant A).val.comp w.group.symm.toMonoidHom

theorem fullDet_apply (g : A.G) : fullDet w (w.group g) = A.det g := by
  change A.det (w.group.symm (w.group g)) = _
  rw [w.group.symm_apply_apply]

structure HalfFlag (p : Sheet D (C.Unip xs s z)) (a : p.system.Oriented)
    (b : BlockData u e (C.Residual xs s z) {y // a.first y} M (specialMap w)) where
  target : b.Selected w p a
  stable : ∀ W ∈ b.p.target.cw, pull (outer target.t) W ∈ b.p.target.cw
  ind : ∀ x v, b.Ordinary x v
  flag : ∀ x v, Restricted (specialMap w) (MonoidHom.id _) (u.linear.rep x)
    (T.rep s (reduced xs s z) v.val) (T.rep s (reduced xs s z) v.val)
    (T.rep s z (u.ind (x,v))) (ind x v).Y (fullDet w) 1
  half : ∀ x v, (flag x v).Half

namespace HalfFlag
variable {b : BlockData u e (C.Residual xs s z) {y // a.first y} M (specialMap w)}
    (d : HalfFlag p a b)

def sections (ht : TwoOrbits xs s) : OrientedSections u p a (b.selected d.target ht) where
  δ := fullDet w
  χ := 1
  t := w.group d.target.t
  odd := (fullDet_apply _).trans d.target.odd
  f := outer d.target.t
  conjugate := outer_position _ _
  stable := d.stable
  proj := rfl
  ind x v :=
    let o := d.ind x v
    ⟨o.B,o.Y,o.cw,o.ind,o.source⟩
  flag := d.flag
  maximal := d.half

include d in
theorem cases (ht : TwoOrbits xs s) (hc : Connected D {y // a.first y} xs s z .I)
    (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
    (len : ∀ x v, GoodCoinvariant.Length b.p.target.category (d.ind x v).Y) :
    TraceCases u :=
  (d.sections ht).cases ht hc hr (d.target.disjoint b ht) len

end HalfFlag
end BlockData
end Langlands

end BMSZ.Theory
