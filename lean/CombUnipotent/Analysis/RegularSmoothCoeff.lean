import CombUnipotent.Analysis.RegularSmooth
import CombUnipotent.Analysis.RegularCoeff

/-!
# Smoothing both sides of a compactly supported regular coefficient

Left translation changes the first variable and multiplication in the
second variable reverses after taking the inverse. We use only finiteness
of the compact measure.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] {f h : G → ℂ}

section

variable (dk : Measure K) (κ : C(K,ℂ))

theorem smoothK_continuous [OpensMeasurableSpace K] [FirstCountableTopology G]
    [LocallyCompactSpace G] [IsFiniteMeasure dk] (hf : Continuous f) :
    Continuous (smoothK dk κ f) := by
  have hc : Continuous (Function.uncurry (fun x : G ↦ fun k : K ↦ κ k * f ((k : G)⁻¹ * x))) := by
    unfold Function.uncurry
    fun_prop
  unfold smoothK
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ := dk) hc isCompact_univ

theorem smoothK_compact [T2Space G] (hf : HasCompactSupport f) :
    HasCompactSupport (smoothK dk κ f) := by
  let t : K × G → G := fun p ↦ (p.1 : G) * p.2
  have ht : Continuous t := by unfold t; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact ((isCompact_univ.prod hf).image ht)
  intro x hx
  by_contra h
  apply hx
  apply integral_eq_zero_of_ae
  filter_upwards with k
  have hz : f ((k : G)⁻¹ * x) = 0 := by
    by_contra hn
    exact h ⟨(k,(k : G)⁻¹ * x),⟨Set.mem_univ _,subset_tsupport f hn⟩,mul_inv_cancel_left _ _⟩
  simp [hz]

end

section
variable [MeasurableSpace G] [BorelSpace K] [SecondCountableTopology G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  (dg : Measure G) [dg.IsHaarMeasure] (dk : Measure K) [IsFiniteMeasure dk]
  (κ η : C(K,ℂ))

omit [T2Space G] in
theorem regCoeff_smoothK_right (hf : Continuous f) (hf' : HasCompactSupport f)
    (hh : Continuous h) (g : G) :
    regCoeff dg f (smoothK dk η h) g = ∫ l : K, η l * regCoeff dg f h (g * l) ∂dk := by
  let F (x : G) (l : K) := star (f x) * (η l * h ((l : G)⁻¹ * (g⁻¹ * x)))
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hs : HasCompactSupport (Function.uncurry F) := by
    apply HasCompactSupport.of_support_subset_isCompact (hf'.prod isCompact_univ)
    intro p hp
    refine ⟨subset_tsupport f ?_,Set.mem_univ _⟩
    intro h₀
    exact hp (by simp [Function.uncurry,F,h₀])
  calc
    _ = ∫ x, ∫ l, F x l ∂dk ∂dg := by simp only [regCoeff,smoothK,F,integral_const_mul]
    _ = ∫ l, ∫ x, F x l ∂dg ∂dk :=
      integral_integral_swap (hc.integrable_of_hasCompactSupport hs)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with l
      rw [regCoeff,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F,mul_inv_rev,mul_assoc]
      ring

omit [T2Space G] in
theorem regCoeff_smoothK_left (hf : Continuous f) (hh : Continuous h)
    (hh' : HasCompactSupport h) (g : G) :
    regCoeff dg (smoothK dk κ f) h g = ∫ k : K, star (κ k) *
      regCoeff dg f h ((k : G)⁻¹ * g) ∂dk := by
  let F (x : G) (k : K) := conj (κ k * f ((k : G)⁻¹ * x)) * h (g⁻¹ * x)
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hs : HasCompactSupport (Function.uncurry F) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((hh'.image (show Continuous fun x : G ↦ g * x by fun_prop)).prod isCompact_univ)
    intro p hp
    refine ⟨⟨g⁻¹ * p.1,subset_tsupport h ?_,mul_inv_cancel_left _ _⟩,Set.mem_univ _⟩
    intro h₀
    exact hp (by simp [Function.uncurry,F,h₀])
  calc
    _ = ∫ x, ∫ k, F x k ∂dk ∂dg := by
      simp only [regCoeff,smoothK,F,integral_mul_const,integral_conj,← starRingEnd_apply]
    _ = ∫ k, ∫ x, F x k ∂dg ∂dk :=
      integral_integral_swap (hc.integrable_of_hasCompactSupport hs)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with k
      rw [← integral_mul_left_eq_self (fun x ↦ F x k) (k : G),regCoeff,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F,map_mul,starRingEnd_apply,mul_inv_rev,inv_inv,inv_mul_cancel_left,mul_assoc]

theorem regCoeff_smoothK (hf : Continuous f) (hf' : HasCompactSupport f)
    (hh : Continuous h) (hh' : HasCompactSupport h) (g : G) :
    regCoeff dg (smoothK dk κ f) (smoothK dk η h) g =
      ∫ k : K, ∫ l : K, star (κ k) * η l * regCoeff dg f h ((k : G)⁻¹ * g * l) ∂dk ∂dk := by
  rw [regCoeff_smoothK_left dg dk κ hf (smoothK_continuous dk η hh) (smoothK_compact dk η hh')]
  simp only [regCoeff_smoothK_right dg dk η hf hf' hh,← integral_const_mul,mul_assoc]

end
section
variable [OpensMeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk] (κ η : C(K,ℂ))
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {τ : Action G Q} (hτ : ∀ v, Continuous fun g ↦ τ g v)

include hτ in
omit [IsTopologicalGroup G] [CompleteSpace Q] in
theorem integrable_smoothK (v : Q) :
    Integrable (fun k : K ↦ κ k • τ k v) dk :=
  (κ.continuous.smul ((hτ v).comp continuous_subtypeVal)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

omit [TopologicalSpace G] [MeasurableSpace K] [IsTopologicalGroup G] [OpensMeasurableSpace K]
  [CompleteSpace Q] in
theorem coeff_translate (τ : Action G Q) (v w : Q) (g k l : G) :
    coeff τ (τ k v) (τ l w) g = coeff τ v w (k⁻¹ * g * l) := by
  rw [coeff,coeff,← (τ k).inner_map_map v (τ (k⁻¹ * g * l) w)]
  have he : τ k (τ (k⁻¹ * g * l) w) = τ g (τ l w) := by
    change (τ k * τ (k⁻¹ * g * l)) w = (τ g * τ l) w
    rw [← map_mul, mul_assoc ((k : G)⁻¹),mul_inv_cancel_left,map_mul]
  rw [he]

include hτ in
omit [IsTopologicalGroup G] in
theorem coeff_averageK (v w : Q) (g : G) :
    coeff τ (∫ k : K, κ k • τ k v ∂dk) (∫ l : K, η l • τ l w ∂dk) g =
      ∫ k : K, ∫ l : K, star (κ k) * η l * coeff τ v w ((k : G)⁻¹ * g * l) ∂dk ∂dk := by
  have hv := integrable_smoothK dk κ hτ v
  have hw := integrable_smoothK dk η hτ w
  let T := (τ g).toContinuousLinearEquiv.toContinuousLinearMap
  have hT : Integrable (fun l : K ↦ T (η l • τ l w)) dk := T.integrable_comp hw
  rw [coeff,← inner_conj_symm,← integral_inner hv,← integral_conj]
  apply integral_congr_ae
  filter_upwards with k
  rw [inner_conj_symm]
  change ⟪κ k • τ k v, T (∫ l : K, η l • τ l w ∂dk)⟫_ℂ = _
  rw [← T.integral_comp_comm hw,← integral_inner hT]
  apply integral_congr_ae
  filter_upwards with l
  rw [map_smul,inner_smul_left,inner_smul_right,starRingEnd_apply,mul_assoc]
  exact congrArg (fun z ↦ star (κ k) * (η l * z)) (coeff_translate τ v w g k l)

include hτ in
omit [IsTopologicalGroup G] in
theorem coeff_smoothK {v w : Q}
    (hv : (∫ k : K, κ k • τ k v ∂dk) = v)
    (hw : (∫ k : K, η k • τ k w ∂dk) = w) (g : G) :
    coeff τ v w g =
      ∫ k : K, ∫ l : K, star (κ k) * η l * coeff τ v w ((k : G)⁻¹ * g * l) ∂dk ∂dk := by
  simpa only [hv,hw] using coeff_averageK dk κ η hτ v w g

end
end BMSZ.Analysis.Positive
