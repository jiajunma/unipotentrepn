import CombUnipotent.Annihilator.ExponentialLie
import CombUnipotent.CountingProof.NeutralNilpotent

/-! # Nilpotence of adjoint operators of nonzero weight

The bound is enlarged to cover the quadratic truncations on the Cartan.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.LieData

variable (D : LieData)

theorem ad_nilpotent (h x : D.L) {c : ℂ} (hc : c ≠ 0) (he : ⁅h,x⁆ = c • x) :
    ∃ n : ℕ, 3 ≤ n ∧ (LieAlgebra.ad ℂ D.L x)^n = 0 := by
  have hn : IsNilpotent (LieAlgebra.ad ℂ D.L x) := by
    apply Neutral.nilpotent_of_commutator (LieAlgebra.ad ℂ D.L h) _ hc
    intro y
    change ⁅h,⁅x,y⁆⁆ - ⁅x,⁅h,y⁆⁆ = c • ⁅x,y⁆
    rw [leibniz_lie, he, smul_lie, add_sub_cancel_right]
  obtain ⟨k, hk⟩ := hn
  exact ⟨k+3, by omega, by rw [pow_add, hk, zero_mul]⟩

end BMSZ.Counting.Continuation.AV.LieData
