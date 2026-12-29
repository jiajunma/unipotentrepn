import CombUnipotent.Annihilator.WallRayDominant
import CombUnipotent.Annihilator.WallSlope
import CombUnipotent.Annihilator.OrbitScale
import CombUnipotent.Annihilator.TopPairing

/-! # A regular composition factor cannot move up at a wall
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

/-- Regular translation along an integral ray transfers a weak
order comparison to a possibly singular dominant parameter. -/
theorem wall_pairing_le (ht : Z.RegularTranslation) [Fintype R.weyl]
    {z p x : B.Weight} (hd : R.DominantWeight z)
    (hp : p - z ∈ R.weightGroup) (hr : R.RegularWeight p) (hdp : R.DominantWeight p)
    (hx : ∀ a : R.positive, 0 < R.pairing a.val x)
    {u v : R.weyl} (hg : u⁻¹ * v ∈ R.integralGroup z)
    (hi : Z.label (v.val p) ∈ Z.factors (u.val p)) :
    R.pairing (v.val z) x ≤ R.pairing (u.val z) x := by
  letI : Fintype (R.integralGroup z) := Fintype.ofFinite _
  let d := R.orbitDirection z
  let m := Fintype.card (R.integralGroup z)
  have hscale : u.val d - v.val d = m • (u.val z - v.val z) :=
    R.orbit_sub_scale m u v hg (R.integral_sum_fixed z)
  have hn (n : ℕ) : 0 ≤ R.pairing (u.val p - v.val p) x +
      (n : ℝ) * R.pairing (u.val d - v.val d) x := by
    obtain ⟨ha,hb⟩ := R.orbit_direction_regular z hd hp hr hdp n
    have he : p + n • d - p ∈ R.weightGroup := by
      rw [add_sub_cancel_left]
      exact R.lattice_integer (R.rootLattice.nsmul_mem (R.orbit_direction_mem z) n)
    have hl : 0 < Z.mult (p + n • d) u v := by
      rw [← ht _ _ he hr hdp ha hb]
      exact List.count_pos_iff.mpr hi
    rw [← R.pairing_nsmul_left, ← R.pairing_add, smul_sub, sub_add_sub_comm,
      ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, R.pairing_diff, sub_nonneg]
    by_cases e : u.val (p + n • d) = v.val (p + n • d)
    · rw [e]
    exact (Z.factor_increases_pairing hx (List.count_pos_iff.mp hl) e).le
  have h := Flag.Roots.slope_nonnegative hn
  rw [hscale, R.pairing_nsmul_left, R.pairing_diff] at h
  have hm : 0 < (m : ℝ) := by exact_mod_cast Fintype.card_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hm)

end BMSZ.Counting.Continuation.AV.Standards
