import CombUnipotent.Howe.Quotients

/-!
# A single compact column detected by a continuous joint map

Comparisons at the bottom column require no filtration. A second map
with the same source, or the same target, need not be tested beforehand.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
open BMSZ.Howe

variable {P : Pair} {X U : Action P.source.G} {Y Z : Action P.target.G}
  {C : P.Column ⊥}

namespace Joint

variable (b : P.Joint X Y)

theorem kills_bot : b.Kills ⊥ := fun _ ↦ bot_le

theorem bottom_multiplicity (a : P.Joint X Y) (hx : C.OnSource X) (hy : C.OnTarget Y)
    (sx : X.Simple) (sy : Y.Simple) (hb : b.Nonzero) (h : ∃ x, b.B x C.v ≠ 0) :
    ∃ c : ℂ, ∀ x w, a.B x w = c • b.B x w := by
  by_cases ha : a.Nonzero
  · have hr := a.same_target b hx hx hy ha hb sy a.kills_bot b.kills_bot
    obtain ⟨e,hf,he⟩ := hx
    have ht := b.finite_column (C := C) hf (b.transfer_source he)
    obtain ⟨c,x,hn,eq⟩ := singular_combination _ _ ht h hr.le
    refine ⟨c,fun u w ↦ ?_⟩
    by_contra hne
    let f := a.subMul b c
    have hf' : f.Nonzero := ⟨u,w,sub_ne_zero.mpr hne⟩
    exact b.same_source f (C := C) ⟨e,hf,he⟩ hf' sx f.kills_bot
      (x := x) hn (sub_eq_zero.mpr eq)
  refine ⟨0,fun x w ↦ ?_⟩
  rw [zero_smul]
  exact Classical.byContradiction fun e ↦ ha ⟨x,w,e⟩

/-- One common nonzero map on the entire oscillator, obtained by
evaluating the two pairings at suitably averaged source vectors. -/
theorem bottom_agreement (a : P.Joint U Y) (hx : C.OnSource X) (hu : C.OnSource U)
    (hy : C.OnTarget Y) (sy : Y.Simple) (hb : b.Nonzero) (ha : a.Nonzero)
    (h : ∃ x, b.B x C.v ≠ 0) :
    ∃ x u, b.B x C.v ≠ 0 ∧ b.B x = a.B u := by
  obtain ⟨x,hx'⟩ := h
  have hr := b.same_target a hx hu hy hb ha sy b.kills_bot a.kills_bot
  obtain ⟨u,hu'⟩ := hr.le (LinearMap.mem_range_self _ x)
  obtain ⟨e,_,he⟩ := hx
  obtain ⟨f,_,hf⟩ := hu
  refine ⟨e x,f u,?_,LinearMap.ext fun w ↦ ?_⟩
  · rwa [b.transfer_source (C := C) he,C.left]
  rw [b.transfer_source (C := C) he,a.transfer_source (C := C) hf]
  exact b.propagate a (C := C) b.kills_bot a.kills_bot hu'.symm w

/-- A proper closed joint image for a shared source. -/
theorem bottom_target (a : P.Joint X Z) (hx : C.OnSource X)
    (hy : C.OnTarget Y) (hz : C.OnTarget Z) (sx : X.Simple)
    (hb : b.Nonzero) (ha : a.Nonzero) (h : ∃ x, b.B x C.v ≠ 0) :
    ∃ R : Relation Y Z, R.space = b.pairedImage a := by
  have hp := b.pairedImage_ne_top a sx hx hy hz b.kills_bot a.kills_bot hb ha (.inl h)
  have hc : IsClosed (b.pairedImage a : Set (Y.V × Z.V)) := isClosed_closure
  obtain ⟨x,w,hb'⟩ := hb
  obtain ⟨u,v,ha'⟩ := ha
  refine ⟨⟨_,hc,?_,hp,⟨_,_,b.mem_pairedImage a x w,hb'⟩,⟨_,_,b.mem_pairedImage a u v,ha'⟩⟩,rfl⟩
  intro g y z h'
  let t := (Y.act g).prodMap (Z.act g)
  have ht : Continuous t := (Y.cont g).prodMap (Z.cont g)
  have hi : b.pairedImage a ≤ (b.pairedImage a).comap t := by
    apply orbitSpan_le (hc.preimage ht)
    rintro ⟨x,w⟩
    change (Y.act g (b.B x w),Z.act g (a.B x w)) ∈ b.pairedImage a
    rw [← b.target_act,← a.target_act]
    exact b.mem_pairedImage a _ _
  exact hi h'

end Joint
end BMSZ.Theory.GoodCoinvariant.Pair
