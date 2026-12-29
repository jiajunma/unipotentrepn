import CombUnipotent.Annihilator.NegativeWeight
import CombUnipotent.Annihilator.ReflectPair
import CombUnipotent.Annihilator.VermaDescending

/-! # Transport through an adjacent negative integral string
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- The positive integral root criterion in the shifted convention. -/
def integralPrimitive (b : R.positive) : Prop :=
  ∀ (ν : B.Weight) (k : ℕ), ν (R.coroot b.val) = (k : ℂ) + 1 →
    R.primitiveIn ν (R.reflect b ν)

theorem negative_step (a : R.simples) (b c : R.positive)
    (he : R.reflect a.val b.val = c.val) (hc : R.integralPrimitive c)
    (ν : B.Weight) (k m r : ℕ) (hk : ν (R.coroot b.val) = (k : ℂ) + 1)
    (hm : ν (R.coroot a.val.val) = -((m : ℂ) + 1))
    (hr : R.reflect b ν (R.coroot a.val.val) = -((r : ℂ) + 1)) :
    R.primitiveIn ν (R.reflect b ν) := by
  have h₁ : R.reflect a.val ν (R.coroot a.val.val) = (m : ℂ) + 1 := by
    rw [R.reflect_negative_pair,hm,neg_neg]
  have h₂ : R.reflect a.val (R.reflect b ν) (R.coroot a.val.val) = (r : ℂ) + 1 := by
    rw [R.reflect_negative_pair,hr,neg_neg]
  obtain ⟨hp,hq⟩ := R.reflect_transport _ _ _ he ν
  have h := hc _ k (hp.trans hk)
  rw [hq] at h
  have g := R.simple_primitive _ a r h₂
  have hi (w : B.Weight) : R.reflect a.val (R.reflect a.val w) = w :=
    (R.reflect a.val).symm_apply_apply _
  rw [hi] at g
  have hn (j : ℕ) : (R.reflect b ν - R.rho) (R.coroot a.val.val) ≠ j := by
    rw [LinearMap.sub_apply,hr,R.simple_rho]
    exact StringOperator.negative_weight r j
  simpa only [hi] using R.primitive_descent a m h₁ hn (R.primitive_trans h g)

end BMSZ.Counting.Continuation.AV.Flag.Roots
