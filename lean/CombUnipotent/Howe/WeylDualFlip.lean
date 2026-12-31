import CombUnipotent.Howe.WeylTests
import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CorootSpan

/-! # Symmetry and normalization of the alternating Cartan moments -/

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open BMSZ.Counting.Continuation.AV
open Module
open scoped Classical
set_option maxHeartbeats 1200000

/-- The determinant sign is unchanged on the inverse element. -/
theorem wsign_inv {D : LieData} {B : Flag D} (R : B.Roots) (w : R.weyl) :
  R.wsign w⁻¹ = R.wsign w := by
  have hg := R.generated R.root_geometry
  unfold Flag.Roots.Generated at hg
  have hw : w ∈ Subgroup.closure (Set.range fun a : R.simples ↦ R.reflection a.val) := by
    rw [hg]
    trivial
  refine Subgroup.closure_induction (motive := fun v _ ↦ R.wsign v⁻¹ = R.wsign v) ?_ ?_ ?_ ?_ hw
  · intro v hv
    obtain ⟨a, rfl⟩ := hv
    have h : R.wsign (R.reflection a.val)⁻¹ * R.wsign (R.reflection a.val) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [R.wsign_reflection, mul_neg_one] at h
    rw [R.wsign_reflection]
    exact neg_eq_iff_eq_neg.mp h
  · rw [inv_one]
  · intro v t _ _ hv ht
    rw [mul_inv_rev, map_mul, map_mul, hv, ht, mul_comm]
  · intro v _ hv
    rw [inv_inv]
    exact hv.symm

/-- Transfer the Weyl action to the second argument of the dual Cartan pairing. -/
theorem orbit_dual_flip {D : LieData} {B : Flag D} (R : B.Roots) (K : D.InvariantForm) (w : R.weyl) (μ ν : B.Weight) :
  w.val μ (R.dualElement K ν) = (w⁻¹ : R.weyl).val ν (R.dualElement K μ) := by
  have h := R.invariant_pair K w μ (w.val.symm ν)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.trans (R.dualElement_symm K μ (w.val.symm ν))

/-- Cancel the root normalization by cross multiplication, including at a wall. -/
theorem coroot_cross {D : LieData} {B : Flag D} (R : B.Roots) (K : D.InvariantForm) (a : R.positive) (μ ν : B.Weight) :
  a.val (R.dualElement K μ) * ν (R.coroot a.val) =
      a.val (R.dualElement K ν) * μ (R.coroot a.val) := by
  obtain ⟨c, hc⟩ := R.coroot_form K a
  rw [hc ν, hc μ]
  ring

end BMSZ.Counting.Continuation.AV.Flag.Roots
