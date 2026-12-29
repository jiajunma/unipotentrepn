import CombUnipotent.Annihilator.Coherent

/-! # Affine mirrors on the full complex dual
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Signed distance before choosing a real projection or a base point. -/
def wallForm (a : R.positive × ℤ) (x : B.Weight) : ℂ :=
  x (R.coroot a.1.val) - (a.2 : ℂ)

/-- Affine coroot reflection at an arbitrary integral level. -/
def mirror (a : R.positive × ℤ) : Equiv.Perm B.Weight :=
  (R.reflect a.1).toEquiv.trans (Equiv.addRight ((a.2 : ℂ) • a.1.val))

theorem mirror_eq (a : R.positive × ℤ) (x : B.Weight) :
    R.mirror a x = R.reflect a.1 x + (a.2 : ℂ) • a.1.val := rfl

theorem mirror_apply (a : R.positive × ℤ) (x : B.Weight) :
    R.mirror a x = x - R.wallForm a x • a.1.val := by
  rw [R.mirror_eq, R.reflect_apply, wallForm, sub_smul]
  abel

theorem wall_change (a b : R.positive × ℤ) (x : B.Weight) :
    R.wallForm b (R.mirror a x) =
      R.wallForm b x - R.wallForm a x * a.1.val (R.coroot b.1.val) := by
  rw [R.mirror_apply]
  simp only [wallForm, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem wall_neg (a : R.positive × ℤ) (x : B.Weight) :
    R.wallForm a (R.mirror a x) = - R.wallForm a x := by
  rw [R.wall_change, R.pair _ a.1.prop]
  ring

theorem mirror_twice (a : R.positive × ℤ) : Function.Involutive (R.mirror a) := by
  intro x
  rw [R.mirror_apply a (R.mirror a x), R.wall_neg, R.mirror_apply, neg_smul]
  abel

end BMSZ.Counting.Continuation.AV.Flag.Roots
