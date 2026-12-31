import CombUnipotent.Theory.StandardRead

/-! # Place a packet in a regular or singular block without choosing its individual labels -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace CharacterSpace.Block

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
    {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {xs : DualPart}
    {I : Type} {X : CharacterSpace (T.G s z)} {B : X.Block I}

/-- Inclusion in the span of the whole block. No coordinates of the
individual special representations are prescribed. -/
structure Within (D : LocalData) (C : Charts T) (xs : DualPart)
    (B : X.Block I) : Prop where
  registered : X ∈ D.characters (T.G s z)
  closed : X.ClosedUnderSubobjects
  member : ∀ a ∈ T.cw s z, T.rep s z a ∈ X.cw
  span : ∀ a : C.Unip xs s z, X.trace (T.rep s z a.val) ∈ LinearMap.range B.expand

namespace Within
variable (h : Within D C xs B)

include h in
theorem entry (a : C.Unip xs s z) :
    ∃! i : I, Nonempty (Action.Match (T.rep s z a.val) (B.π i)) :=
  B.trace_index h.registered h.closed (h.member _ a.property.irr.1) a.property.irr.2 (h.span a)

def index (A : GoodTower.Representatives (T.rep s z) (T.cw s z)) : C.Unip xs s z ↪ I where
  toFun a := (h.entry a).exists.choose
  inj' := by
    intro a b e
    have m := (h.entry a).exists.choose_spec
    change (h.entry a).exists.choose = (h.entry b).exists.choose at e
    rw [e] at m
    let n := (h.entry b).exists.choose_spec.some
    exact Subtype.ext (A.separate _ a.property.irr.1 _ b.property.irr.1 ⟨m.some.trans n.symm⟩)

def identifies (A : GoodTower.Representatives (T.rep s z) (T.cw s z)) (a : C.Unip xs s z) :
    Action.Match (T.rep s z a.val) (B.π (h.index A a)) :=
  (h.entry a).exists.choose_spec.some

end Within
end CharacterSpace.Block

end BMSZ.Theory
