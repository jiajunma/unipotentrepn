import CombUnipotent.LeviExtension.MeanRegular

/-! # Replacing the coefficients of one relation under a covariance law -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {G N ι : Type} [Group G] [AddCommGroup N] [Module ℂ N]
  {H : Subgroup G}

/-- No finite dimensionality is required of the space of values. -/
theorem replace_coefficients (R : Dual ℂ (H → ℂ)) (hR : ∀ c, R (fun _ ↦ c) = c)
    (D : H → End ℂ N) (hi : ∀ h, Function.Injective (D h))
    (x : G → N) (hx : ∀ k (h : H), x (k * h.val) = D h (x k))
    (T : Finset ι) (b : ι → G → ℂ) (y : ι → G → N)
    (hy : ∀ i ∈ T, ∀ k (h : H), y i (k * h.val) = D h (y i k))
    (he : ∀ k, x k = ∑ i ∈ T, b i k • y i k) (k : G) :
    x k = ∑ i ∈ T, averaged R (b i) k • y i k := by
  have eq (h : H) : x k = ∑ i ∈ T, b i (k*h.val) • y i k := by
    apply hi h
    rw [← hx,he,map_sum]
    exact Finset.sum_congr rfl fun i hT ↦ by rw [map_smul,hy i hT]
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  have hd : (fun _ : H ↦ l (x k)) =
      ∑ i ∈ T, l (y i k) • (fun h : H ↦ b i (k*h.val)) := by
    funext h
    rw [Finset.sum_apply,eq h,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,Pi.smul_apply,smul_eq_mul,
      smul_eq_mul,mul_comm]
  rw [map_sub,sub_eq_zero,← hR (l (x k)),hd,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl

end BMSZ.Theory.LeviExtension.CompactBase
