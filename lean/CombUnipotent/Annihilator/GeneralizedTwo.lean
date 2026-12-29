import CombUnipotent.Annihilator.WeightTwo

/-! # Injectivity of the raising-lowering composite on generalized weight two -/

namespace BMSZ.Counting.Continuation.AV
open Module LieModule

variable (D : LieData) {h e f x : D.L}

theorem LieData.ef_preserves (t : IsSl2Triple h e f) (x : D.L) :
    ⁅h,⁅e,⁅f,x⁆⁆⁆ = ⁅e,⁅f,⁅h,x⁆⁆⁆ := by
  rw [leibniz_lie,leibniz_lie h f x,t.lie_h_e_nsmul,t.lie_h_f_nsmul,
    two_smul,two_smul,neg_lie,add_lie,add_lie,lie_add,lie_neg,lie_add,
    add_neg_cancel_left]

theorem LieData.generalized_two (t : IsSl2Triple h e f) (n : ℕ)
    (hn : ((toEnd ℂ D.L D.L h - (2 : ℂ) • 1)^n) x = 0)
    (hz : ⁅e,⁅f,x⁆⁆ = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    refine D.ef_two t ?_ hz
    apply sub_eq_zero.mp
    apply ih hn
    change ⁅e,⁅f,⁅h,x⁆ - (2 : ℂ) • x⁆⁆ = 0
    rw [lie_sub,lie_smul,lie_sub,lie_smul,← D.ef_preserves t,hz,lie_zero,smul_zero,
      sub_zero]

end BMSZ.Counting.Continuation.AV
