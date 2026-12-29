import CombUnipotent.Howe.WeightL2

/-!
# Continuity of the weighted wave packet transform into L²

The ordinary rapid decay estimate in the phase variables permits
arbitrary polynomial weights. Only a single continuous Schwartz
seminorm is used for each weight.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter OpenCell.Kernel FourierTransform
open scoped SchwartzMap InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def weighted (g : 𝓢(V,ℂ)) (n : ℕ) (f : 𝓢(V,ℂ)) (z : V × V) : ℂ :=
  (wt z ^ n : ℝ) • amplitude g f z

theorem weighted_norm (g : 𝓢(V,ℂ)) (n : ℕ) (f : 𝓢(V,ℂ)) (z : V × V) :
    ‖weighted g n f z‖ = wt z ^ n * ‖amplitude g f z‖ := by
  rw [weighted,norm_smul,Real.norm_of_nonneg (pow_nonneg (wt_pos _).le _)]

theorem weighted_bound (g : 𝓢(V,ℂ)) (n m : ℕ) :
    ∃ p : Seminorm ℂ 𝓢(V,ℂ), Continuous p ∧
      ∀ f z, ‖weighted g n f z‖ ≤ p f * ‖(wt z ^ m)⁻¹‖ := by
  obtain ⟨p,hp,h⟩ := amplitude_bound g (m+n)
  refine ⟨p,hp,fun f z ↦ ?_⟩
  have hm := pow_pos (wt_pos z) m
  rw [weighted_norm,Real.norm_of_nonneg (inv_nonneg.mpr hm.le),← div_eq_mul_inv,
    le_div_iff₀ hm,mul_comm,← mul_assoc,← pow_add]
  exact h f z

theorem weighted_square (g : 𝓢(V,ℂ)) (n : ℕ) (f : 𝓢(V,ℂ)) :
    MemLp (weighted g n f) 2 := by
  obtain ⟨m,hm⟩ := weight_square V
  obtain ⟨p,_,h⟩ := weighted_bound g n m
  have hw : Continuous (fun z : V × V ↦ wt z ^ n) :=
    (continuous_const.add continuous_norm).pow n
  exact hm.of_le_mul (c := p f) (hw.smul (amplitude_cont g f)).aestronglyMeasurable
    (Eventually.of_forall (h f))

def weightedLinear (g : 𝓢(V,ℂ)) (n : ℕ) :
    𝓢(V,ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (V × V)) where
  toFun f := (weighted_square g n f).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(weighted_square g n (u+v)).coeFn_toLp,(weighted_square g n u).coeFn_toLp,
      (weighted_square g n v).coeFn_toLp,Lp.coeFn_add ((weighted_square g n u).toLp _)
        ((weighted_square g n v).toLp _)] with z h h₁ h₂ he
    rw [h,he,Pi.add_apply,h₁,h₂]
    have hw : window g (u+v) z.1 = window g u z.1 + window g v z.1 := by
      ext; simp [add_mul]
    simp only [weighted,amplitude,hw,FourierTransform.fourier_add,add_apply,smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(weighted_square g n (c • u)).coeFn_toLp,(weighted_square g n u).coeFn_toLp,
      Lp.coeFn_smul c ((weighted_square g n u).toLp _)] with z h h₁ he
    rw [RingHom.id_apply,h,he,Pi.smul_apply,h₁]
    have hw : window g (c • u) z.1 = c • window g u z.1 := by
      ext; simp [mul_assoc]
    simp only [weighted,amplitude,hw,FourierTransform.fourier_smul,smul_apply]
    exact smul_comm _ _ _

def weightedAnalysis (g : 𝓢(V,ℂ)) (n : ℕ) :
    𝓢(V,ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (V × V)) where
  toLinearMap := weightedLinear g n
  cont := by
    obtain ⟨m,hm⟩ := weight_square V
    obtain ⟨p,hp,h⟩ := weighted_bound g n m
    have hh (f) : ‖weightedLinear g n f‖ ≤ p f * ‖hm.toLp _‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(weighted_square g n f).coeFn_toLp,hm.coeFn_toLp] with z h₁ h₂
      change ‖(weighted_square g n f).toLp _ z‖ ≤ _
      rw [h₁,h₂]
      exact h _ _
    apply continuous_of_continuousAt_zero (weightedLinear g n)
    rw [ContinuousAt,map_zero,tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hh
      ((hp.mul continuous_const).tendsto' _ _ (by simp))

end BMSZ.Analysis.Heisenberg.Kernel
