import CombUnipotent.Analysis.IntegralMarkOrbitStrings
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The pencil combination is an eigenvector with eigenvalue z -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (X : End ℂ V) (z : ℂ) (v : V)

/-- The pencil combination is an eigenvector with eigenvalue z. -/
theorem pencil_block_positive (X : End ℂ V) (z : ℂ) (v : V)
    (h : (X ^ (n + 2)) v = z ^ 2 • (X ^ n) v) :
    X ((X ^ (n + 1)) v + z • (X ^ n) v) =
      z • ((X ^ (n + 1)) v + z • (X ^ n) v) := by
  have hp (m : ℕ) : (X ^ (m + 1)) v = X ((X ^ m) v) := by
    rw [pow_succ', Module.End.mul_apply]
  have h₁ : X ((X ^ (n + 1)) v) = (X ^ (n + 2)) v := by
    simpa [Nat.add_assoc] using (hp (n + 1)).symm
  have h₂ : X ((X ^ n) v) = (X ^ (n + 1)) v := (hp n).symm
  calc
    X ((X ^ (n + 1)) v + z • (X ^ n) v) =
        (X ^ (n + 2)) v + z • X ((X ^ n) v) := by
      rw [map_add, map_smul, h₁]
    _ = z ^ 2 • (X ^ n) v + z • (X ^ (n + 1)) v := by
      rw [h, h₂]
    _ = z • ((X ^ (n + 1)) v + z • (X ^ n) v) := by
      simp only [smul_add, smul_smul, pow_two]
      exact add_comm _ _

end BMSZ.Theory.LeviExtension.Effective
