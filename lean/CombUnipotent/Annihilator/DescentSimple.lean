import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.PositiveBracket

/-! # Every positive root goes to an ambient simple root
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem conjugate_simple (a : R.positive) :
    ∃ (w : R.weyl) (u : R.simples), w.val a.val = u.val.val := by
  by_contra hs
  have step (s : R.simples) (w : R.weyl) (hw : w.val a.val ∈ R.positive) :
      R.reflect s.val (w.val a.val) ∈ R.positive := by
    apply R.simple_preserves s ⟨_,hw⟩
    intro he
    exact hs ⟨w,s,congrArg Subtype.val he⟩
  have hpos (w : R.weyl) : w.val a.val ∈ R.positive := by
    have hw : w ∈ Subgroup.closure (Set.range fun s : R.simples ↦ R.reflection s.val) := by
      rw [R.generated R.root_geometry]
      trivial
    induction hw using Subgroup.closure_induction_left
    · exact a.prop
    · rename_i t ht z _ ih
      obtain ⟨s,rfl⟩ := ht
      exact step s z ih
    · rename_i t ht z _ ih
      obtain ⟨s,rfl⟩ := ht
      exact step s z ih
  have h : R.reflect a a.val ∈ R.positive := hpos (R.reflection a)
  rw [R.reflect_self] at h
  exact R.neg_not_positive a h

end BMSZ.Counting.Continuation.AV.Flag.Roots
