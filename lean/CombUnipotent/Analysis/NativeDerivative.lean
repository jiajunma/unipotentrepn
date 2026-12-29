import CombUnipotent.Analysis.NativePacket

/-! # Differentiating a family of rank-one integrals in all scalar tests -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel

open OpenCell.Kernel MeasureTheory Filter Topology
open scoped SchwartzMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (g f : 𝓢(V,ℂ))

theorem amplitude_integrable (k : ℕ) :
    Integrable fun z ↦ ‖amplitude g f z‖ * wt z ^ k := by
  have h : Polynomial (fun z : V × V ↦ (wt z : ℂ)^k) := by
    refine ⟨by unfold wt; fun_prop, fun p _ ↦ ⟨k, p 1, apply_nonneg _ _, fun z ↦ ?_⟩⟩
    have he := map_smul_eq_mul p ((wt z : ℂ)^k) (1:ℂ)
    rw [smul_eq_mul, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (wt_pos _), mul_comm] at he
    exact he.le
  have ht := (h.applied g f (ContinuousLinearMap.id ℂ ℂ)).1.norm
  simpa only [ContinuousLinearMap.id_apply, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (wt_pos _)] using ht

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {F : Type} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]
  {A : X → F} {J : X × X → F} {d : V × V → X}
  {B C : ℝ → X →L[ℝ] X}

/-- The derivative is represented by a single vector, independent of
the tempered distribution used to test the orbit. -/
theorem differentiate_packet (h : Polynomial A) (hj : Polynomial J)
    (hd : Continuous d) (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖d z‖ ≤ M * wt z ^ 2)
    (hc : Continuous B) (hc' : Continuous C)
    (he : ∀ z t, ∀ L : F →L[ℂ] ℂ,
      HasDerivAt (fun s ↦ L (A (B s z))) (L (J (B t z, C t z))) t) :
    ∃ v, ∀ L : F →L[ℂ] ℂ,
      HasDerivAt (fun t ↦ ∫ z, amplitude g f z * L (A (B t (d z)))) (L v) 0 := by
  let R := fun t ↦ (B t).prod (C t)
  have hR : Continuous R := continuous_clm_apply.mpr fun x ↦
    (hc.clm_apply (continuous_const (y := x))).prodMk (hc'.clm_apply continuous_const)
  have h₀ := hj.at_zero hd hb hR
  refine ⟨h₀.value g f, fun L ↦ ?_⟩
  obtain ⟨k, M, hM, hi⟩ := (hj.image L).family hb hR (normSeminorm ℂ ℂ) continuous_norm
  let a := fun t z ↦ amplitude g f z * L (A (B t (d z)))
  let b := fun t z ↦ amplitude g f z * L (J (R t (d z)))
  have h₁ (t) : Continuous (a t) :=
    (amplitude_cont g f).mul (L.continuous.comp (h.continuous.comp ((B t).continuous.comp hd)))
  have h₂ : Integrable (a 0) := ((h.at_zero hd hb hc).applied g f L).1
  have h₃ : Integrable (b 0) := (h₀.applied g f L).1
  have H (z) (t) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      ‖b t z‖ ≤ M * (‖amplitude g f z‖ * wt z ^ k) := by
    unfold b
    rw [norm_mul, mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (hi t ht z) (norm_nonneg _)
  rw [(h₀.applied g f L).2]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := a) (F' := b)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun t ↦ (h₁ t).aestronglyMeasurable) h₂ h₃.aestronglyMeasurable
    (Eventually.of_forall H) ((amplitude_integrable g f k).const_mul M)
    (Eventually.of_forall fun z t _ ↦ (he (d z) t L).const_mul _)).2

end BMSZ.Analysis.Heisenberg.Kernel
