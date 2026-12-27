import CombUnipotent.Analysis.OpenCellGeometryGrowth
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Polynomial control of translations in the Schwartz topology -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped NNReal SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def shift (y : V) : 𝓢(V,ℂ) →L[ℂ] 𝓢(V,ℂ) := SchwartzMap.compSubConstCLM ℂ y

theorem shift_apply (y : V) (f : 𝓢(V,ℂ)) (x : V) : shift y f x = f (x-y) := rfl

theorem shift_deriv (y : V) (f : 𝓢(V,ℂ)) (x : V) (n : ℕ) :
    iteratedFDeriv ℝ n (shift y f) x = iteratedFDeriv ℝ n f (x-y) := by
  change iteratedFDeriv ℝ n (fun z ↦ f (z-y)) x = _
  rw [iteratedFDeriv_comp_sub]

omit [NormedSpace ℝ V] in
def wt (x : V) : ℝ := 1 + ‖x‖

omit [NormedSpace ℝ V] in
theorem wt_one (x : V) : 1 ≤ wt x := le_add_of_nonneg_right (norm_nonneg _)

omit [NormedSpace ℝ V] in
theorem wt_pos (x : V) : 0 < wt x := zero_lt_one.trans_le (wt_one x)

omit [NormedSpace ℝ V] in
theorem wt_mul (x y : V) : wt x ≤ wt y * wt (x-y) := by
  have h := norm_add_le (x-y) y
  rw [sub_add_cancel] at h
  unfold wt
  nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg (x-y))]

def jet (k n : ℕ) : Seminorm ℂ 𝓢(V,ℂ) :=
  let c : ℝ≥0 := ⟨2^k,by positivity⟩
  c • (Finset.Iic (k,n)).sup (schwartzSeminormFamily ℂ V ℂ)

theorem continuous_jet (k n : ℕ) : Continuous (jet (V := V) k n) :=
  continuous_const.mul ((schwartz_withSeminorms ℂ V ℂ).continuous_finsetSup_seminorm _)

theorem jet_le (f : 𝓢(V,ℂ)) (x : V) (k n : ℕ) :
    wt x ^ k * ‖iteratedFDeriv ℝ n f x‖ ≤ jet k n f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k,n)) le_rfl le_rfl f x

theorem seminorm_shift (k n : ℕ) (y : V) (f : 𝓢(V,ℂ)) :
    SchwartzMap.seminorm ℂ k n (shift y f) ≤ wt y ^ k * jet k n f := by
  have hy := pow_nonneg (wt_pos y).le k
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (mul_nonneg hy (apply_nonneg _ _))
  intro x
  rw [shift_deriv]
  have hb : ‖x‖ ≤ wt y * wt (x-y) :=
    (le_add_of_nonneg_left zero_le_one).trans (wt_mul x y)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hb k)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (jet_le _ _ _ _) hy

theorem shift_bound (q : Seminorm ℂ 𝓢(V,ℂ)) (hq : Continuous q) :
    ∃ (k : ℕ) (p : Seminorm ℂ 𝓢(V,ℂ)), Continuous p ∧
      ∀ y f, q (shift y f) ≤ wt y ^ k * p f := by
  refine (schwartz_withSeminorms ℂ V ℂ).induction_add_of_continuous (motive := fun q ↦
    ∃ (k : ℕ) (p : Seminorm ℂ 𝓢(V,ℂ)), Continuous p ∧
      ∀ y f, q (shift y f) ≤ wt y ^ k * p f) ?_ ?_ ?_ ?_ ?_ hq
  · exact fun i ↦ ⟨i.1,jet i.1 i.2,continuous_jet _ _,seminorm_shift i.1 i.2⟩
  · exact ⟨0,0,continuous_const,by simp⟩
  · intro r s hr hs
    obtain ⟨k,p,hp,he⟩ := hr
    obtain ⟨m,t,ht,hf⟩ := hs
    refine ⟨k+m,p+t,hp.add ht,fun y f ↦ ?_⟩
    change r _ + s _ ≤ _ * (p f + t f)
    rw [mul_add]
    exact add_le_add ((he y f).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (wt_one _) (Nat.le_add_right _ _)) (apply_nonneg _ _)))
      ((hf y f).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (wt_one _) (Nat.le_add_left _ _)) (apply_nonneg _ _)))
  · intro r s h hs
    obtain ⟨k,p,hp,he⟩ := hs
    exact ⟨k,p,hp,fun y f ↦ (h _).trans (he y f)⟩
  · intro r c hr
    obtain ⟨k,p,hp,he⟩ := hr
    refine ⟨k,c • p,continuous_const.mul hp,fun y f ↦ ?_⟩
    change (c:ℝ) * _ ≤ _ * ((c:ℝ) * p f)
    rw [mul_left_comm _ (c:ℝ)]
    exact mul_le_mul_of_nonneg_left (he y f) c.val_nonneg

end BMSZ.Analysis.OpenCell.Kernel
