import CombUnipotent.Continuation.Catalogue

/-! # Multiplicity one and the computed support in (3.23) -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {xs : DualPart} {s : Kind} {i : Branch} {p q : Pair}
variable [Finite G] [Finite H] {L : Type} [Fintype L]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G}
  {h : DualOrbit xs (root s)}

namespace Catalogue
variable (T : Catalogue S φ h i) (ht : T.Cutoff A)

include ht in
theorem active_code {l : L} (hl : Active S A φ l) :
    T.code l ∈ DirectSupport h i ∧ weight S φ l = 1 := by
  obtain ⟨p,q,a,b,hp,hq,he⟩ := T.fromLabel l
  have hm := (ht l p q a b he hl.2).mp hl.1
  have hu := T.weight_le l a b hp hq he hm
  have hj := joint_one h (ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hl.2) hu))
  have hw := T.weight_eq l a b he hj
  split at hw
  · next hx => exact ⟨⟨p,q,hj,joint_branches h i hj,hx.symm⟩,hw⟩
  · exact (hl.2 hw).elim

include ht in
theorem thin : Thin S A φ := by
  intro l ha
  by_cases he : weight S φ l = 0
  · exact he.le.trans (Nat.zero_le 1)
  · exact (T.active_code ht ⟨ha,he⟩).2.le

include ht in
theorem represented (v : DirectSupport h i) :
    ∃ l : L, Active S A φ l ∧ T.code l = v.val := by
  obtain ⟨p,q,hj,_,he⟩ := v.prop
  obtain ⟨hp,hq,hm⟩ := joint_pos (hj ▸ one_ne_zero)
  obtain ⟨l,hl⟩ := T.toLabel p q i (goodBranch (good xs s)) hp hq
  have hc : T.code l = encode xs s i (p,q) := hl
  have hw : weight S φ l ≠ 0 := by
    rw [T.weight_eq l i (goodBranch (good xs s)) hl hj,ite_eq_left hc]
    exact one_ne_zero
  exact ⟨l,⟨(ht _ _ _ _ _ hl hw).mpr hm,hw⟩,hc.trans he⟩

/-- From the stabilizer-active part of Irr_S to the actual left cell. -/
def identify (ht : T.Cutoff A) :
    {l // Active S A φ l} ≃ DirectSupport h i := by
  refine Equiv.ofBijective (fun l ↦ ⟨T.code l.val,(T.active_code ht l.prop).1⟩) ⟨?_,?_⟩
  · exact fun _ _ he ↦ Subtype.ext (T.inj (congrArg Subtype.val he))
  · intro v
    obtain ⟨l,hv,he⟩ := T.represented ht v
    exact ⟨⟨l,hv⟩,Subtype.ext he⟩

theorem code_identify (ht : T.Cutoff A) (l : {l // Active S A φ l}) :
    (T.identify ht l).val = T.code l.val := rfl

theorem identify_iff (ht : T.Cutoff A) (l : L) :
    Active S A φ l ↔ T.code l ∈ DirectSupport h i := by
  refine ⟨fun hl ↦ (T.active_code ht hl).1,fun hl ↦ ?_⟩
  obtain ⟨k,hk,he⟩ := T.represented ht ⟨_,hl⟩
  exact T.inj he ▸ hk

end Catalogue

end BMSZ.Counting.Continuation
