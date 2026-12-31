import CombUnipotent.Analysis.OpenCellGeometryKernelBound

/-! # Schwartz wave packets by translation on the Fourier side -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

open FourierTransform
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
def phase (ξ x : V) : ℂ := (Real.fourierChar ⟪ξ,x⟫_ℝ : ℂ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_norm (ξ x : V) : ‖phase ξ x‖ = 1 := Circle.norm_coe _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_continuous : Continuous (fun z : V × V ↦ phase z.1 z.2) := by
  simp only [phase,Real.fourierChar_apply]
  fun_prop

def modulate (ξ : V) (f : 𝓢(V,ℂ)) : 𝓢(V,ℂ) := 𝓕⁻ (shift ξ (𝓕 f))

theorem modulate_apply (ξ : V) (f : 𝓢(V,ℂ)) (x : V) :
    modulate ξ f x = phase ξ x * f x := by
  unfold modulate
  rw [← SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
  rw [← integral_add_right_eq_self
    (fun t : V ↦ Real.fourierChar ⟪t,x⟫_ℝ • (shift ξ (𝓕 f)) t) ξ]
  have he : f x = ∫ t, Real.fourierChar ⟪t,x⟫_ℝ • (𝓕 f) t := by
    rw [← Real.fourierInv_eq,SchwartzMap.fourierInv_coe,fourierInv_fourier_eq]
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [shift_apply,add_sub_cancel_right,inner_add_left,AddChar.map_add_eq_mul]
  simp only [phase,Circle.smul_def,Circle.coe_mul,smul_eq_mul]
  ring

theorem modulate_continuous : Continuous (fun z : V × 𝓢(V,ℂ) ↦ modulate z.1 z.2) :=
  (fourierInvCLM ℂ 𝓢(V,ℂ)).continuous.comp
    (continuous_shift_joint.comp (continuous_fst.prodMk
      ((fourierCLM ℂ 𝓢(V,ℂ)).continuous.comp continuous_snd)))

theorem modulate_bound (q : Seminorm ℂ 𝓢(V,ℂ)) (hq : Continuous q) :
    ∃ (k : ℕ) (p : Seminorm ℂ 𝓢(V,ℂ)), Continuous p ∧
      ∀ y f, q (modulate y f) ≤ wt y ^ k * p f := by
  let I := fourierInvCLM ℂ 𝓢(V,ℂ)
  let T := fourierCLM ℂ 𝓢(V,ℂ)
  obtain ⟨k,p,hp,he⟩ := shift_bound (q.comp I.toLinearMap) (hq.comp I.continuous)
  exact ⟨k,p.comp T.toLinearMap,hp.comp T.continuous,fun y f ↦ he y (T f)⟩

end BMSZ.Analysis.OpenCell.Kernel
