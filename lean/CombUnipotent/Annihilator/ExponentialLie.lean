import CombUnipotent.Annihilator.Adjoint
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Module.Rat

/-! # A finite exponential as a Lie automorphism

Compare the prescribed complex sum with the rational exponential
of the nilpotent adjoint derivation.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.LieData

open Module

variable (D : LieData)

theorem exponential_lie (x : D.L) (n : ℕ) (hn : (LieAlgebra.ad ℂ D.L x)^n = 0) :
    ∃ w : D.L ≃ₗ⁅ℂ⁆ D.L, ∀ u, w u = D.exponential (x,n) u := by
  letI : Module ℚ D.L := Module.compHom D.L (algebraMap ℚ ℂ)
  -- The Jacobi identity gives the derivation rule for the adjoint action.
  let d : LieDerivation ℂ D.L D.L :=
    { toLinearMap := LieAlgebra.ad ℂ D.L x
      leibniz' := by
        intro a b
        change ⁅x, ⁅a, b⁆⁆ = ⁅a, ⁅x, b⁆⁆ - ⁅b, ⁅x, a⁆⁆
        rw [leibniz_lie, sub_eq_add_neg, add_comm]
        rw [lie_skew] }
  have hd : d.toLinearMap ^ n = 0 := hn
  refine ⟨LieDerivation.exp d ⟨n, hd⟩, fun u => ?_⟩
  -- Use the given truncation bound for both exponential sums.
  change IsNilpotent.exp d.toLinearMap u = _
  rw [IsNilpotent.exp_eq_sum hd]
  simp only [exponential, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv, Rat.cast_natCast]

end BMSZ.Counting.Continuation.AV.LieData

end
