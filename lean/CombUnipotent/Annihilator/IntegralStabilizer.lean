import CombUnipotent.Annihilator.IncidentSystem
import CombUnipotent.Annihilator.RootTranslations

/-! # Integral roots and the stabilizer of a root-lattice coset
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Stabilizers computed in the affine group on the original weight space. -/
theorem mirror_stabilizer (z : B.Weight) (g : Equiv.Perm B.Weight) :
    (g ∈ R.mirrorGroup ∧ g z = z) ↔
      g ∈ Subgroup.closure (R.mirror '' {a | R.wallForm a z = 0}) := by
  obtain ⟨S, ha, hz, he⟩ := R.incident_system z
  have hfix (a) (h : S.val a z = 0) : S.act a z = z := by
    rw [ha, R.mirror_apply, (he a).mp h, zero_smul, sub_zero]
  have hs := S.stabilizer hz hfix g
  have hset : {a | S.val a z = 0} = {a | R.wallForm a z = 0} := Set.ext he
  rw [WallSystem.group, ha, hset] at hs
  exact hs

theorem integral_of_root_difference (z : B.Weight) (w : R.weyl)
    (h : w.val z - z ∈ R.rootLattice) : w ∈ R.integralGroup z := by
  have hf : R.atWeight z w z = z := by rw [R.atWeight_apply, sub_self, map_zero, zero_add]
  have hm := (R.mirror_stabilizer z _).mp ⟨R.atWeight_mem z w h, hf⟩
  obtain ⟨v, hv, he⟩ := R.through_integral z hm
  rwa [← R.atWeight_injective z he]

end BMSZ.Counting.Continuation.AV.Flag.Roots
