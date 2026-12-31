import CombUnipotent.Analysis.IntegralMarkOrbitStrings
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # Combine the two memberships and cancel their nonzero scalar factors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (X : End ℂ V) (z : ℂ) (v : V)

/-- Combine the two memberships and cancel their nonzero scalar factors. -/
theorem pencil_block_pair (H : Submodule ℂ V) (hz : z ≠ 0) (hp : ((X ^ (n + 1)) v + z • (X ^ n) v) ∈ H) (hm : ((X ^ (n + 1)) v - z • (X ^ n) v) ∈ H) : (X ^ (n + 1)) v ∈ H ∧ (X ^ n) v ∈ H := by
  have h₂ : (2 : ℂ) • (X ^ (n + 1)) v ∈ H := by
    have h := H.add_mem hp hm
    have heq : ((X ^ (n + 1)) v + z • (X ^ n) v) +
        ((X ^ (n + 1)) v - z • (X ^ n) v) =
        (2 : ℂ) • (X ^ (n + 1)) v := by module
    rwa [heq] at h
  have ha : (X ^ (n + 1)) v ∈ H := by
    have h := H.smul_mem (2 : ℂ)⁻¹ h₂
    rwa [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h
  have h₂z : (2 * z) • (X ^ n) v ∈ H := by
    have h := H.sub_mem hp hm
    have heq : ((X ^ (n + 1)) v + z • (X ^ n) v) -
        ((X ^ (n + 1)) v - z • (X ^ n) v) =
        (2 * z) • (X ^ n) v := by module
    rwa [heq] at h
  have hb : (X ^ n) v ∈ H := by
    have h := H.smul_mem (2 * z)⁻¹ h₂z
    have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
    rwa [inv_smul_smul₀ h2z] at h
  exact ⟨ha, hb⟩

end BMSZ.Theory.LeviExtension.Effective
