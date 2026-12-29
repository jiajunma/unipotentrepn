import CombUnipotent.Annihilator.WallRay
import CombUnipotent.Annihilator.NaturalHighest

/-! # A regular ray in the original integral coset
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) (z : B.Weight) [Fintype (R.integralGroup z)]

/-- Only the integral roots at the original parameter constrain the ray. -/
theorem orbit_direction_regular (hd : R.DominantWeight z) {p : B.Weight}
    (hp : p - z ∈ R.weightGroup) (hr : R.RegularWeight p) (hdp : R.DominantWeight p)
    (n : ℕ) :
    R.RegularWeight (p + n • R.orbitDirection z) ∧
      R.DominantWeight (p + n • R.orbitDirection z) := by
  rw [R.strictly_dominant]
  intro α hα m he
  have hδ := R.orbit_direction_mem z
  have ha : R.integral z α := by
    obtain ⟨i, hi⟩ := hp α hα
    obtain ⟨j, hj⟩ := R.lattice_integer (R.rootLattice.nsmul_mem hδ n) α hα
    refine ⟨-(m : ℤ) - j - i, ?_⟩
    rw [LinearMap.add_apply, hj] at he
    rw [LinearMap.sub_apply] at hi
    push_cast
    linear_combination he - hi
  obtain ⟨k, hk⟩ := StringOperator.nonnegative_integral _ ha (hd α hα)
  apply (R.strictly_dominant p).mp ⟨hr, hdp⟩ α hα (m + n * (Fintype.card (R.integralGroup z) * k))
  rw [LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul,
    R.orbit_direction_pair z ⟨α, hα⟩ ha, hk] at he
  push_cast
  linear_combination he

end BMSZ.Counting.Continuation.AV.Flag.Roots
