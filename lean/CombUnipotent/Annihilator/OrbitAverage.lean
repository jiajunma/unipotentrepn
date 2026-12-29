import CombUnipotent.Annihilator.Dominance

/-!
# The mean of a Weyl orbit in the invariant pairing

Reflection in a positive root negates its coroot evaluation. Their
orbit sum vanishes even on the full Cartan dual with central directions.
-/

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) [Fintype R.weyl]

theorem sum_coroot_orbit (x : B.Weight) (α : R.positive) :
    ∑ w : R.weyl, (w.val x (R.coroot α.val)).re = 0 := by
  let f : R.weyl → ℝ := fun w ↦ (w.val x (R.coroot α.val)).re
  -- Left multiplication by the reflection negates the coroot evaluation.
  have hneg (w : R.weyl) :
      f (Equiv.mulLeft (R.reflection α) w) = -f w := by
    change (R.reflect α (w.val x) (R.coroot α.val)).re =
      -(w.val x (R.coroot α.val)).re
    rw [R.reflect_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, R.pair _ α.prop, mul_two,
      ← Complex.neg_re]
    congr 1
    abel
  have h := Equiv.sum_comp (Equiv.mulLeft (R.reflection α)) f
  simp only [hneg, Finset.sum_neg_distrib] at h
  change ∑ w : R.weyl, f w = 0
  linarith

theorem sum_pairing_orbit (x q : B.Weight) :
    ∑ w : R.weyl, R.pairing (w.val x) q = 0 := by
  unfold pairing
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro α hα
  rw [← Finset.sum_mul]
  -- The translated orbit has the same sum as the original orbit.
  have h := Equiv.sum_comp (Equiv.mulLeft u)
    (fun w : R.weyl ↦ (w.val x (R.coroot α)).re)
  change (∑ w : R.weyl, (u.val (w.val x) (R.coroot α)).re) =
    ∑ w : R.weyl, (w.val x (R.coroot α)).re at h
  rw [h, R.sum_coroot_orbit x ⟨α, hα⟩, zero_mul]

theorem exists_nonneg_pairing (x q : B.Weight) :
    ∃ w : R.weyl, 0 ≤ R.pairing (w.val x) q := by
  by_contra! h
  have hlt : ∑ w : R.weyl, R.pairing (w.val x) q < 0 :=
    Finset.sum_neg (fun w _ ↦ h w) Finset.univ_nonempty
  rw [R.sum_pairing_orbit] at hlt
  exact (lt_irrefl _) hlt

end BMSZ.Counting.Continuation.AV.Flag.Roots
