import CombUnipotent.Annihilator.WeightOrigin

/-! # Root translations in the group of integral affine reflections
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

def mirrorGroup : Subgroup (Equiv.Perm B.Weight) :=
  Subgroup.closure (Set.range R.mirror)

theorem mirror_mem (a : R.positive × ℤ) : R.mirror a ∈ R.mirrorGroup :=
  Subgroup.subset_closure (Set.mem_range_self a)

theorem linear_mem (w : R.weyl) : w.val.toEquiv ∈ R.mirrorGroup := by
  refine Subgroup.closure_induction
    (motive := fun (u : B.Weight ≃ₗ[ℂ] B.Weight) _ ↦ u.toEquiv ∈ R.mirrorGroup)
    ?_ R.mirrorGroup.one_mem (fun _ _ _ _ hu hv ↦ R.mirrorGroup.mul_mem hu hv)
    (fun _ _ hu ↦ R.mirrorGroup.inv_mem hu) w.prop
  rintro _ ⟨a, rfl⟩
  have he : (R.reflect a).toEquiv = R.mirror (a, 0) := by
    ext x : 1
    rw [R.mirror_eq]
    simp
  rw [he]
  exact R.mirror_mem _

theorem translate_mem {q : B.Weight} (hq : q ∈ R.rootLattice) :
    Equiv.addRight q ∈ R.mirrorGroup := by
  refine AddSubgroup.closure_induction (motive := fun x _ ↦ Equiv.addRight x ∈ R.mirrorGroup)
    ?_ ?_ ?_ ?_ hq
  · intro x hx
    let a : R.positive := ⟨x, hx⟩
    have he : Equiv.addRight x = R.mirror (a, 1) * R.mirror (a, 0) := by
      ext y : 1
      change y + x = R.mirror (a, 1) (R.mirror (a, 0) y)
      simp only [R.mirror_eq, Int.cast_one, Int.cast_zero, one_smul, zero_smul, add_zero]
      rw [show R.reflect a (R.reflect a y) = y from (R.reflect a).symm_apply_apply y]
    rw [he]
    exact R.mirrorGroup.mul_mem (R.mirror_mem _) (R.mirror_mem _)
  · have he : Equiv.addRight (0 : B.Weight) = 1 := by ext x : 1; exact add_zero x
    rw [he]
    exact R.mirrorGroup.one_mem
  · intro x y _ _ hx hy
    have he : Equiv.addRight (x + y) = Equiv.addRight y * Equiv.addRight x := by
      ext t : 1
      exact (add_assoc t x y).symm
    rw [he]
    exact R.mirrorGroup.mul_mem hy hx
  · intro x _ hx
    have he : Equiv.addRight (-x) = (Equiv.addRight x)⁻¹ := by
      ext t : 1
      exact (sub_eq_add_neg t x).symm
    rw [he]
    exact R.mirrorGroup.inv_mem hx

theorem atWeight_mem (z : B.Weight) (w : R.weyl)
    (h : w.val z - z ∈ R.rootLattice) : R.atWeight z w ∈ R.mirrorGroup := by
  have he : R.atWeight z w = Equiv.addRight (z - w.val z) * w.val.toEquiv := by
    ext x : 1
    rw [R.atWeight_apply, map_sub]
    change _ = w.val x + (z - w.val z)
    abel
  rw [he]
  exact R.mirrorGroup.mul_mem (R.translate_mem (by
    rw [← neg_sub]; exact R.rootLattice.neg_mem h)) (R.linear_mem w)

end BMSZ.Counting.Continuation.AV.Flag.Roots
