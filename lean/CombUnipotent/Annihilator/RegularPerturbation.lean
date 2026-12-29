import CombUnipotent.Annihilator.RootGeometry

/-! # Perturbation away from all walls
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem regular_perturbation (z p : B.Weight)
    (hp : ∀ a : R.positive, z (R.coroot a.val) = 0 → p (R.coroot a.val) ≠ 0) :
  ∃ t : ℂ, R.RegularWeight (z + t • p) := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (fun a : R.positive =>
      -z (R.coroot a.val) / p (R.coroot a.val)))
  refine ⟨t, ?_⟩
  intro b hb hz
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hz
  by_cases h : p (R.coroot b) = 0
  · exact hp ⟨b, hb⟩ (by simpa [h] using hz) h
  · apply ht
    refine Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, ?_⟩
    change -z (R.coroot b) / p (R.coroot b) = t
    symm
    apply (eq_div_iff h).mpr
    rw [add_comm] at hz
    exact eq_neg_of_add_eq_zero_left hz

end BMSZ.Counting.Continuation.AV.Flag.Roots
