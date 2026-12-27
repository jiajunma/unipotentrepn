import CombUnipotent.Analysis.SchwartzExpansion
import CombUnipotent.Analysis.OpenCellGeometryKernelShift

/-! # Uniform rapid decay in the center of a translated Schwartz window -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open OpenCell.Kernel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def window (g f : 𝓢(X,ℂ)) (z : X) : 𝓢(X,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ f (shift z g)

@[simp] theorem window_apply (g f : 𝓢(X,ℂ)) (z x : X) :
    window g f z x = f x * g (x-z) := by
  rw [window,SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,smul_eq_mul,shift_apply]

theorem continuous_window [FiniteDimensional ℝ X] (g f : 𝓢(X,ℂ)) :
    Continuous (window g f) :=
  (SchwartzMap.smulLeftCLM (F := ℂ) f).continuous.comp (continuous_shift g)

theorem deriv_window (g f : 𝓢(X,ℂ)) (z x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (window g f z) x‖ ≤
      ‖iteratedFDeriv ℝ n (exterior f g) (x,x-z)‖ := by
  let L : X →L[ℝ] X × X := (ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x ↦ by
    change ‖(x,x)‖ ≤ _
    rw [Prod.norm_def,max_self,one_mul]
  have he : ⇑(window g f z) = shift (0,z) (exterior f g) ∘ L := by
    ext t
    simp [shift_apply,L]
  rw [he]
  refine (deriv_pull L hl _ _ _).trans_eq ?_
  rw [shift_deriv,show L x - (0,z) = (x,x-z) by simp [L]]

theorem window_bound (g f : 𝓢(X,ℂ)) (z : X) (a k n : ℕ) :
    wt z ^ a * SchwartzMap.seminorm ℂ k n (window g f z) ≤
      2^a * weight (a+k) n (exterior f g) := by
  have hz := pow_pos (wt_pos z) a
  rw [mul_comm (wt z ^ a),← le_div_iff₀ hz]
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (div_nonneg
    (mul_nonneg (by positivity) (apply_nonneg _ _)) hz.le) (fun x ↦ ?_)
  let p := (x,x-z)
  have he : wt z ≤ 2 * wt p := by
    have h₁ : ‖x‖ ≤ ‖p‖ := norm_fst_le p
    have h₂ : ‖x-z‖ ≤ ‖p‖ := norm_snd_le p
    have h₃ := norm_sub_le x (x-z)
    rw [sub_sub_cancel] at h₃
    unfold wt
    linarith
  have hx : ‖x‖ ≤ wt p := (norm_fst_le p).trans (le_add_of_nonneg_left zero_le_one)
  rw [le_div_iff₀ hz]
  calc
    _ ≤ wt p ^ k * ‖iteratedFDeriv ℝ n (exterior f g) p‖ * (2 * wt p)^a :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx k)
        (deriv_window g f z x n) (norm_nonneg _) (pow_nonneg (wt_pos p).le k))
          (pow_le_pow_left₀ (wt_pos z).le he a) hz.le
          (mul_nonneg (pow_nonneg (wt_pos p).le k) (norm_nonneg _))
    _ = 2^a * (wt p ^ (a+k) * ‖iteratedFDeriv ℝ n (exterior f g) p‖) := by
      rw [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_bound le_rfl le_rfl (exterior f g) p)
      (by positivity)

theorem window_estimate (g : 𝓢(X,ℂ)) (a : ℕ) (p : Seminorm ℂ 𝓢(X,ℂ)) (hp : Continuous p) :
    ∃ q : Seminorm ℂ 𝓢(X,ℂ), Continuous q ∧ ∀ z f, wt z^a * p (window g f z) ≤ q f := by
  refine (schwartz_withSeminorms ℂ X ℂ).induction_add_of_continuous (motive := fun p ↦
    ∃ q : Seminorm ℂ 𝓢(X,ℂ), Continuous q ∧ ∀ z f, wt z^a * p (window g f z) ≤ q f)
    ?_ ?_ ?_ ?_ ?_ hp
  · rintro ⟨k,n⟩
    let t := exteriorLeft (X := X) g
    refine ⟨((2 : ℝ≥0)^a) • (weight (a+k) n).comp t.toLinearMap,
      continuous_const.mul ((weight_cont _ _).comp t.continuous),fun z f ↦ ?_⟩
    change wt z ^ a * SchwartzMap.seminorm ℂ k n (window g f z) ≤
      ((↑((2:ℝ≥0)^a)):ℝ) * weight (a+k) n (exterior f g)
    simpa using window_bound g f z a k n
  · exact ⟨0,continuous_const,by simp⟩
  · rintro r s ⟨u,hu,hr⟩ ⟨v,hv,hs⟩
    refine ⟨u+v,hu.add hv,fun z f ↦ ?_⟩
    rw [add_apply,mul_add]
    exact add_le_add (hr z f) (hs z f)
  · rintro r s h ⟨u,hu,hs⟩
    exact ⟨u,hu,fun z f ↦ (mul_le_mul_of_nonneg_left (h _)
      (pow_nonneg (wt_pos z).le _)).trans (hs z f)⟩
  · rintro r c ⟨u,hu,hr⟩
    refine ⟨c • u,continuous_const.mul hu,fun z f ↦ ?_⟩
    change wt z^a * ((c:ℝ) * r _) ≤ (c:ℝ) * u f
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr z f) c.val_nonneg

end BMSZ.Analysis.Heisenberg.Kernel
