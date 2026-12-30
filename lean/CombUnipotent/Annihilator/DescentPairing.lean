import CombUnipotent.Annihilator.WallUnique
import CombUnipotent.Annihilator.WallMinimum
import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.PositiveBracket

/-! # The two Weyl labels on an isolated simple wall
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem opposite_label (a : R.positive) (w : R.weyl) (hw : w.val a.val ∈ R.positive) :
    (w * R.reflection a).val a.val ∉ R.positive := by
  change w.val (R.reflect a a.val) ∉ R.positive
  rw [R.reflect_self,map_neg]
  exact R.neg_not_positive ⟨_,hw⟩

theorem paired_labels (a : R.positive) (w : R.weyl) :
    w * R.reflection a * R.reflection a = w := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change w.val (R.reflect a (R.reflect a x)) = w.val x
  exact congrArg w.val ((R.reflect a).symm_apply_apply _)

variable (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)
    (a : R.positive) (hz : ∀ b : R.positive, (lam+q.val) (R.coroot b.val) = 0 ↔ b = a)

include hz in
theorem isolated_survives (v : R.weyl) (hv : v.val a.val ∉ R.positive) :
    Disjoint (R.descents lam v) (Q.wall lam q : Set _) := by
  apply Set.disjoint_left.mpr
  rintro s ⟨b,_,h,hb⟩ hs
  have he := (hz b).mp ((R.on_wall Q lam q b s h).mp hs)
  exact hv (he ▸ hb)

include hz in
theorem isolated_fixed :
    (R.reflection a).val (lam + q.val) = lam + q.val := by
  change R.reflect a (lam+q.val) = _
  rw [R.reflect_apply,(hz a).mpr rfl,zero_smul,sub_zero]

include hz in
theorem isolated_stabilizer (hd : R.DominantWeight (lam+q.val)) (w : R.weyl) :
    w.val (lam+q.val) = lam+q.val ↔ w = 1 ∨ w = R.reflection a := by
  have hs := R.isolated_fixed Q lam q a hz
  have ht : (R.reflection a).val a.val ∉ R.positive := by
    change R.reflect a a.val ∉ R.positive
    rw [R.reflect_self]
    exact R.neg_not_positive a
  have hv := R.isolated_survives Q lam q a hz _ ht
  refine ⟨fun hw ↦ ?_,?_⟩
  · by_cases hp : w.val a.val ∈ R.positive
    · have he : (w * R.reflection a).val (lam+q.val) = (R.reflection a).val (lam+q.val) := by
        change w.val ((R.reflection a).val (lam+q.val)) = _
        rw [hs,hw]
      have he' := R.wall_unique Q lam q hd (w * R.reflection a) (R.reflection a)
        (R.isolated_survives Q lam q a hz _ (R.opposite_label a w hp)) hv he
      left
      exact mul_right_cancel (he'.trans (one_mul _).symm)
    right
    exact R.wall_unique Q lam q hd w _ (R.isolated_survives Q lam q a hz w hp) hv
      (hw.trans hs.symm)
  rintro (rfl | rfl)
  · rfl
  exact hs

end BMSZ.Counting.Continuation.AV.Flag.Roots
