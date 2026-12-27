import CombUnipotent.Analysis.SchwartzComplete
import CombUnipotent.Analysis.TensorAssocLift

/-! # The Schwartz exterior product and its projective estimate -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def weight (k n : ℕ) : Seminorm ℂ 𝓢(X,ℂ) :=
  ((2 : ℝ≥0)^k) • (Finset.Iic (k,n)).sup (schwartzSeminormFamily ℂ X ℂ)

theorem weight_cont (k n : ℕ) : Continuous (weight (X := X) k n) :=
  continuous_const.mul (Seminorm.continuous_finsetSup fun i _ ↦
    (schwartz_withSeminorms ℂ X ℂ).continuous_seminorm i)

theorem weight_bound {k n a b : ℕ} (ha : a ≤ k) (hb : b ≤ n) (u : 𝓢(X,ℂ)) (x : X) :
    (1 + ‖x‖)^a * ‖iteratedFDeriv ℝ b u x‖ ≤ weight k n u := by
  simpa only [weight,smul_apply,NNReal.smul_def,NNReal.coe_pow,NNReal.coe_ofNat,
    smul_eq_mul] using!
    (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k,n)) ha hb u x)

theorem deriv_pull (L : X →L[ℝ] Y) (h : ‖L‖ ≤ 1) (f : 𝓢(Y,ℂ)) (x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth n) _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

theorem exterior_bound (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) (k n : ℕ) (x : X × Y) :
    ‖x‖^k * ‖iteratedFDeriv ℝ n (fun t : X × Y ↦ u t.1 * v t.2) x‖ ≤
      (2:ℝ)^n * weight k n u * weight k n v := by
  let p := ContinuousLinearMap.fst ℝ X Y
  let q := ContinuousLinearMap.snd ℝ X Y
  have hp : ‖p‖ ≤ 1 := p.opNorm_le_bound zero_le_one (fun t ↦ by
    rw [one_mul]; exact norm_fst_le t)
  have hq : ‖q‖ ≤ 1 := q.opNorm_le_bound zero_le_one (fun t ↦ by
    rw [one_mul]; exact norm_snd_le t)
  have hx : ‖x‖ ≤ (1 + ‖p x‖) * (1 + ‖q x‖) := by
    change ‖x‖ ≤ (1 + ‖x.1‖) * (1 + ‖x.2‖)
    rw [Prod.norm_def]
    apply max_le <;> nlinarith [norm_nonneg x.1,norm_nonneg x.2,
      mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)]
  have hc := norm_iteratedFDeriv_mul_le ((u.smooth n).comp p.contDiff)
    ((v.smooth n).comp q.contDiff) x le_rfl
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) hc (norm_nonneg _)
    (by positivity)).trans ?_
  rw [mul_pow,Finset.mul_sum,← Nat.cast_ofNat (n := 2) (R := ℝ),← Nat.cast_pow,
    ← Nat.sum_range_choose, Nat.cast_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hu := (mul_le_mul_of_nonneg_left (deriv_pull p hp u x i)
    (show 0 ≤ (1+‖p x‖)^k by positivity)).trans
    (weight_bound le_rfl (Finset.mem_range_succ_iff.mp hi) u _)
  have hv := (mul_le_mul_of_nonneg_left (deriv_pull q hq v x (n-i))
    (show 0 ≤ (1+‖q x‖)^k by positivity)).trans
    (weight_bound le_rfl (Nat.sub_le n i) v _)
  exact le_trans (by ring_nf; exact le_rfl :
    _ ≤ (n.choose i : ℝ) * ((1 + ‖p x‖)^k * ‖iteratedFDeriv ℝ i (u ∘ p) x‖) *
      ((1 + ‖q x‖)^k * ‖iteratedFDeriv ℝ (n-i) (v ∘ q) x‖))
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv (by positivity)
      (mul_nonneg (by positivity) (apply_nonneg _ _)))

def exterior (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) : 𝓢(X × Y,ℂ) where
  toFun x := u x.1 * v x.2
  smooth' := ((u.smooth _).comp contDiff_fst).mul ((v.smooth _).comp contDiff_snd)
  decay' k n := ⟨_,exterior_bound u v k n⟩

@[simp] theorem exterior_apply (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) (x : X × Y) :
    exterior u v x = u x.1 * v x.2 := rfl

end BMSZ.Analysis.Heisenberg.Kernel
