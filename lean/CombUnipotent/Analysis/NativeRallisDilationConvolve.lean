import CombUnipotent.Analysis.NativeRallisDilationStep
import CombUnipotent.Analysis.OpenCellCompactExtensionCoordinates

/-! # Left convolution of compact sections and right derivatives -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] (dk : Measure K) [IsFiniteMeasure dk]

def convolve (φ f : C(K,ℂ)) : C(K,ℂ) where
  toFun z := ∫ k, φ k * f (k⁻¹*z) ∂dk
  continuous_toFun := by
    have hi : Integrable (fun k ↦ ‖φ k‖) dk :=
      (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
    refine continuous_of_dominated (fun z ↦
      (show Continuous (fun k ↦ φ k * f (k⁻¹*z)) by fun_prop).aestronglyMeasurable)
      ?_ (hi.mul_const ‖f‖) (Eventually.of_forall fun k ↦ by fun_prop)
    intro z
    filter_upwards with k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

theorem convolve_apply (φ f : C(K,ℂ)) (z : K) :
    convolve dk φ f z = ∫ k, φ k * f (k⁻¹*z) ∂dk := rfl

variable [Measure.IsMulLeftInvariant dk] {φ f g : C(K,ℂ)} {d : ℝ → K}

theorem Covariant.convolve (h : Covariant χ φ) (f : C(K,ℂ)) :
    Covariant χ (Dilation.convolve dk φ f) := by
  intro s z
  rw [convolve_apply,convolve_apply,← integral_mul_left_eq_self
    (fun k ↦ φ k * f (k⁻¹*(s.val*z))) s.val,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [h s,mul_inv_rev,mul_assoc,mul_assoc,inv_mul_cancel_left]

omit [Measure.IsMulLeftInvariant dk] in
theorem Derivative.convolve (hd : Direction d) (h : Derivative d f g) (φ : C(K,ℂ)) :
    Derivative d (Dilation.convolve dk φ f) (Dilation.convolve dk φ g) := by
  intro z
  let F := fun t k ↦ φ k * f (k⁻¹*(z*d t))
  let G := fun t k ↦ φ k * g (k⁻¹*(z*d t))
  have hf (t) : Continuous (F t) := by unfold F; fun_prop
  have hg (t) : Continuous (G t) := by unfold G; fun_prop
  have hi : Integrable (fun k ↦ ‖φ k‖) dk :=
    (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
  have hb (k) (t : ℝ) (_ : t ∈ Set.univ) : ‖G t k‖ ≤ ‖φ k‖ * ‖g‖ := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
  have he (k t) (_ : t ∈ Set.univ) : HasDerivAt (fun u ↦ F u k) (G t k) t := by
    simpa only [F,G,mul_assoc] using
      (Extension.Direction.full hd h (k⁻¹*z) t).const_mul (φ k)
  have hr := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (univ_mem : Set.univ ∈ 𝓝 (0:ℝ))
    (Eventually.of_forall fun t ↦ (hf t).aestronglyMeasurable)
    ((hf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg 0).aestronglyMeasurable (Eventually.of_forall hb) (hi.mul_const ‖g‖)
    (Eventually.of_forall he)).2
  simpa only [F,G,hd.zero,mul_one,convolve_apply] using hr

end BMSZ.Analysis.StarExact.Dilation
