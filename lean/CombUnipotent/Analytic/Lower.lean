import CombUnipotent.Analytic.Action

/-! # Removing a step from the lowering string -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module
variable {L : Type*} [LieRing L] {h e f : L}

/-- A vector at the end of a lowering string obeys a shorter relation after shifting its weight. -/
theorem cut_lowering [LieAlgebra ℂ L] (t : IsSl2Triple h e f) {z : L} (n : ℕ)
    (hk : ⁅f, ⁅e, z⁆⁆ = 0) (hz : (toEnd ℂ L L f ^ (n+1)) z = 0) :
    (toEnd ℂ L L f ^ n) (⁅h, z⁆ - (n : ℂ) • z) = 0 := by
  have hmove := (adjointAction t).flip.move n z
  change (toEnd ℂ L L f ^ (n + 1)) ⁅e, z⁆ =
    ⁅e, (toEnd ℂ L L f ^ (n + 1)) z⁆ +
      ((n : ℂ) + 1) •
        (-⁅h, (toEnd ℂ L L f ^ n) z⁆ -
          (n : ℂ) • (toEnd ℂ L L f ^ n) z) at hmove
  have hleft : (toEnd ℂ L L f ^ (n + 1)) ⁅e, z⁆ = 0 := by
    rw [pow_succ, Module.End.mul_apply]
    change (toEnd ℂ L L f ^ n) ⁅f, ⁅e, z⁆⁆ = 0
    rw [hk, map_zero]
  rw [hleft, hz, lie_zero, zero_add] at hmove
  have hzero :
      -⁅h, (toEnd ℂ L L f ^ n) z⁆ -
        (n : ℂ) • (toEnd ℂ L L f ^ n) z = 0 :=
    (smul_eq_zero.mp hmove.symm).resolve_left
      (Nat.cast_add_one_ne_zero (R := ℂ) n)
  have hw := weight_pow (h := h) f (-2)
    (by rw [t.lie_lie_smul_f ℂ, neg_smul]) n z
  calc
    (toEnd ℂ L L f ^ n) (⁅h, z⁆ - (n : ℂ) • z) =
        (toEnd ℂ L L f ^ n) ⁅h, z⁆ -
          (n : ℂ) • (toEnd ℂ L L f ^ n) z := by
      rw [map_sub, map_smul]
    _ = ⁅h, (toEnd ℂ L L f ^ n) z⁆ +
          (n : ℂ) • (toEnd ℂ L L f ^ n) z := by
      rw [hw]
      module
    _ = -(-⁅h, (toEnd ℂ L L f ^ n) z⁆ -
          (n : ℂ) • (toEnd ℂ L L f ^ n) z) := by
      module
    _ = -0 := by rw [hzero]
    _ = 0 := neg_zero

/-- The shift preserves the extra kernel condition in the disjointness argument. -/
theorem shift_lowering [LieAlgebra ℂ L] (t : IsSl2Triple h e f) {z : L} (hk : ⁅f, ⁅e, z⁆⁆ = 0)
    (a : ℂ) :
    ⁅f, ⁅e, ⁅h, z⁆ - a • z⁆⁆ = 0 := by
  rw [shift_of_raising t z a, lie_sub, lie_smul, lowering_kernel_stable t hk,
    hk, smul_zero, sub_zero]

end BMSZ.Counting.Analytic
