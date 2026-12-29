import CombUnipotent.Annihilator.FullWeights
import CombUnipotent.Annihilator.Auxiliary
import CombUnipotent.Annihilator.RootGeometry
import CombUnipotent.Annihilator.Generators

/-! # An integral direction parallel to orbit differences
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots) (z : B.Weight) [Fintype (R.integralGroup z)]

/-- An integral displacement that scales every difference on the integral orbit. -/
def orbitDirection : B.Weight :=
  Fintype.card (R.integralGroup z) • z - ∑ w : R.integralGroup z, w.val.val z

theorem integral_sum_fixed (g : R.integralGroup z) :
  g.val.val (∑ w : R.integralGroup z, w.val.val z) = ∑ w : R.integralGroup z, w.val.val z := by
  rw [map_sum]
  exact (Equiv.sum_comp (Equiv.mulLeft g) (fun w : R.integralGroup z ↦ w.val.val z))

theorem orbit_direction_mem :
  R.orbitDirection z ∈ R.rootLattice := by
  unfold orbitDirection
  have h : (∑ _w : R.integralGroup z, z) = Fintype.card (R.integralGroup z) • z := by
    rw [Finset.sum_const, Finset.card_univ]
  rw [← h, ← Finset.sum_sub_distrib]
  apply R.rootLattice.sum_mem
  intro w _
  rw [← neg_sub]
  exact R.rootLattice.neg_mem (R.fullWeights.root.integral_le z w.prop)

theorem orbit_direction_pair (a : R.positive) (ha : R.integral z a.val) :
  R.orbitDirection z (R.coroot a.val) =
       (Fintype.card (R.integralGroup z) : ℂ) * z (R.coroot a.val) := by
  let t := ∑ w : R.integralGroup z, w.val.val z
  have hfix : R.reflect a t = t := by
    have h := R.integral_sum_fixed z (⟨R.reflection a, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩ : R.integralGroup z)
    change R.reflect a t = t at h
    exact h
  have hsmul : t (R.coroot a.val) • a.val = 0 := by
    have h := hfix
    rw [R.reflect_apply] at h
    exact sub_eq_self.mp h
  have ha0 : a.val ≠ 0 := ((R.complete _).mp a.prop).1
  have ht : t (R.coroot a.val) = 0 :=
    (smul_eq_zero.mp hsmul).resolve_right ha0
  change (Fintype.card (R.integralGroup z) • z - t) (R.coroot a.val) =
    (Fintype.card (R.integralGroup z) : ℂ) * z (R.coroot a.val)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, ht, sub_zero, nsmul_eq_mul]

end BMSZ.Counting.Continuation.AV.Flag.Roots
