import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.FullWeights

/-! # The displacement of the half sum lies in the full weight lattice
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem rho_displacement (w : R.weyl) : w.val R.rho - R.rho ∈ R.fullWeights.Q := by
  have step (u : R.simples) (z : R.weyl) (hz : z.val R.rho - R.rho ∈ R.fullWeights.Q) :
      R.reflect u.val (z.val R.rho) - R.rho ∈ R.fullWeights.Q := by
    have hs : R.reflect u.val R.rho - R.rho ∈ R.fullWeights.Q := by
      rw [R.reflect_apply,R.simple_rho,one_smul,sub_right_comm,sub_self,zero_sub]
      exact R.fullWeights.Q.neg_mem (R.fullWeights.roots (AddSubgroup.subset_closure u.val.prop))
    have ht : R.reflect u.val (z.val R.rho - R.rho) ∈ R.fullWeights.Q :=
      R.fullWeights.stable (R.reflection u.val) _ hz
    rw [map_sub] at ht
    simpa only [sub_add_sub_cancel] using R.fullWeights.Q.add_mem ht hs
  have hw : w ∈ Subgroup.closure (Set.range fun s : R.simples ↦ R.reflection s.val) := by
    rw [R.generated R.root_geometry]
    trivial
  induction hw using Subgroup.closure_induction_left
  · change R.rho - R.rho ∈ R.fullWeights.Q
    rw [sub_self]
    exact R.fullWeights.Q.zero_mem
  · rename_i t ht z _ ih
    obtain ⟨u,rfl⟩ := ht
    exact step u z ih
  · rename_i t ht z _ ih
    obtain ⟨u,rfl⟩ := ht
    exact step u z ih

end BMSZ.Counting.Continuation.AV.Flag.Roots
