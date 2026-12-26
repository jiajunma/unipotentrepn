import CombUnipotent.Orbit.Neutral

/-! # The entire triple preserves the real form and infinitesimal bilinear form -/

noncomputable section

namespace BMSZ.Orbit.StringSpace
open LinearMap Module ClassicalSpace
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem factor_rev (i : Fin n) : factor i.rev = factor i := by
  rw [factor,factor,Fin.val_rev,Nat.cast_sub (by omega)]
  push_cast
  ring

variable (D : ClassicalSpace V)

theorem neutral_real (n : ℕ) : RealElement (space D n) (neutral n) := by
  constructor
  · intro x y
    change pairing D n (neutral n x) y + pairing D n x (neutral n y) = 0
    rw [pairing_apply,pairing_apply,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [neutral_apply,neutral_apply,twice_rev]
    simp
  · intro x
    ext i
    change D.J (neutral n x i) = neutral n (real D n x) i
    rw [neutral_apply,neutral_apply,real_apply,map_smulₛₗ]
    simp

theorem lowering_skew (n : ℕ) : lowering n ∈ (space D n).g := by
  intro x y
  change pairing D n (lowering n x) y + pairing D n x (lowering n y) = 0
  rw [pairing_apply,pairing_apply,Fin.sum_univ_succ,Fin.sum_univ_castSucc
    (fun i ↦ weight i * D.B (x i) (lowering n y i.rev))]
  simp only [lowering_zero,map_zero,LinearMap.zero_apply,mul_zero,zero_add,add_zero,
    Fin.rev_last,Fin.rev_succ,Fin.rev_castSucc,lowering_succ,factor_rev,step,map_smul,
    LinearMap.smul_apply,neg_mul,Finset.sum_neg_distrib,neg_add_cancel]

theorem lowering_real (n : ℕ) : RealElement (space D n) (lowering n) := by
  refine ⟨lowering_skew D n,fun x ↦ ?_⟩
  ext i
  change D.J (lowering n x i) = lowering n (real D n x) i
  cases i using Fin.cases <;> simp [factor,real_apply,map_smulₛₗ]

end BMSZ.Orbit.StringSpace
