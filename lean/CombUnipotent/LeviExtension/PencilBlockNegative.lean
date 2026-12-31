import CombUnipotent.Analysis.IntegralMarkOrbitStrings
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The pencil vector has eigenvalue -z -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (X : End ℂ V) (z : ℂ) (v : V)

/-- The pencil vector has eigenvalue -z. -/
theorem pencil_block_negative (h : (X ^ (n + 2)) v = z ^ (2 : ℕ) • (X ^ n) v) :
    X ((X ^ (n + 1)) v - z • (X ^ n) v) =
      (-z) • ((X ^ (n + 1)) v - z • (X ^ n) v) := by
  have h1 : (X ^ (n + 1)) v = X ((X ^ n) v) := by
    rw [pow_succ', Module.End.mul_apply]
  have h2 : (X ^ (n + 2)) v = X ((X ^ (n + 1)) v) := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ', Module.End.mul_apply]
  calc
    X ((X ^ (n + 1)) v - z • (X ^ n) v) =
        (X ^ (n + 2)) v - z • (X ^ (n + 1)) v := by
      rw [map_sub, map_smul, ← h1, ← h2]
    _ = z ^ (2 : ℕ) • (X ^ n) v - z • (X ^ (n + 1)) v := by
      rw [h]
    _ = (-z) • ((X ^ (n + 1)) v - z • (X ^ n) v) := by
      module

end BMSZ.Theory.LeviExtension.Effective
