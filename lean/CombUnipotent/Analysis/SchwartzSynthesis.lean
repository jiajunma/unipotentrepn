import CombUnipotent.Analysis.SchwartzGrowth

/-! # Absolute integration of vector packets in every continuous seminorm -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open OpenCell.Kernel OpenCell.Frechet FourierTransform
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {F : Type} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  {A : V × V → F}

namespace Polynomial

variable (h : Polynomial A) (g : 𝓢(V,ℂ))

include h in
theorem envelope (p : Seminorm ℂ F) (hp : Continuous p) :
    ∃ (q : Seminorm ℂ 𝓢(V,ℂ)) (b : V × V → ℝ), Continuous q ∧ Integrable b ∧
      (∀ x, 0 ≤ b x) ∧
      ∀ f x, p (amplitude g f x • A x) ≤ q f * b x := by
  obtain ⟨k,C,hC,hb⟩ := h.bound p hp
  let m := (volume : Measure (V × V)).integrablePower
  obtain ⟨q,hq,he⟩ := amplitude_bound g (m+k)
  have hi : Integrable (fun x : V × V ↦ (wt x ^ m)⁻¹) := by
    have : (volume : Measure (V × V)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      constructor
    have h' := Measure.integrable_pow_neg_integrablePower (volume : Measure (V × V))
    have heq (x : V × V) : (1 + ‖x‖)^(-(m:ℝ)) = (wt x ^ m)⁻¹ := by
      rw [Real.rpow_neg (by positivity),Real.rpow_natCast]; rfl
    simp_rw [← heq]
    exact h'
  refine ⟨q,_,hq,hi.const_mul C,fun x ↦ mul_nonneg hC
    (inv_nonneg.mpr (pow_nonneg (wt_pos _).le _)),fun f x ↦ ?_⟩
  rw [map_smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans ?_
  rw [← mul_assoc (q f),← div_eq_mul_inv,le_div_iff₀ (pow_pos (wt_pos x) m)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he f x) hC)
  rw [pow_add]; ring_nf; exact le_rfl

variable [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [T2Space F]

include h in
omit [CompleteSpace F] [T2Space F] in
theorem integrable (f : 𝓢(V,ℂ)) :
    SummableIn volume (fun z ↦ amplitude g f z • A z) := by
  let : (uniformity F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace F := UniformSpace.pseudoMetricSpace _
  apply SummableIn.of_bound ((amplitude_cont g f).smul h.continuous).stronglyMeasurable
  intro p hp
  obtain ⟨q,b,_,hi,_,he⟩ := h.envelope g p hp
  exact ⟨_,hi.const_mul (q f),he f⟩

def value (f : 𝓢(V,ℂ)) := (h.integrable g f).integral

omit [T2Space F] in
theorem applied (f : 𝓢(V,ℂ)) (L : F →L[ℂ] ℂ) :
    Integrable (fun z ↦ amplitude g f z * L (A z)) ∧
      L (h.value g f) = ∫ z, amplitude g f z * L (A z) := by
  simpa only [value,map_smul,smul_eq_mul] using (h.integrable g f).represents L

omit [IsUniformAddGroup F] [FirstCountableTopology F] [CompleteSpace F] in
theorem dual_ext {x y : F} (e : ∀ L : F →L[ℂ] ℂ, L x = L y) : x = y := by
  by_contra hn
  obtain ⟨p,hp⟩ := (PolynormableSpace.withSeminorms ℂ F).separating_of_T1
    (x-y) (sub_ne_zero.mpr hn)
  obtain ⟨L,_,he⟩ := norming p.property (x-y)
  exact hp (by rw [← he,map_sub,e,sub_self,norm_zero])

def sumLinear : 𝓢(V,ℂ) →ₗ[ℂ] F where
  toFun := h.value g
  map_add' u v := by
    apply dual_ext
    intro L
    rw [map_add,(h.applied g _ L).2,(h.applied g u L).2,(h.applied g v L).2,
      ← integral_add (h.applied g u L).1 (h.applied g v L).1]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have he : window g (u+v) p.1 = window g u p.1 + window g v p.1 := by
      ext; simp [add_mul]
    simp only [amplitude,he,FourierTransform.fourier_add,add_apply,add_mul]
  map_smul' c u := by
    apply dual_ext
    intro L
    rw [map_smul,(h.applied g _ L).2,(h.applied g u L).2,← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    have he : window g (c • u) p.1 = c • window g u p.1 := by
      ext; simp [mul_assoc]
    simp only [amplitude,he,FourierTransform.fourier_smul,smul_apply,smul_eq_mul,
      mul_assoc,RingHom.id_apply]

def synthesis : 𝓢(V,ℂ) →L[ℂ] F where
  toLinearMap := h.sumLinear g
  cont := by
    apply (PolynormableSpace.withSeminorms ℂ F).continuous_of_continuous_comp
    intro p
    obtain ⟨q,b,hq,hi,hb,he⟩ := h.envelope g p.val p.property
    let c : ℝ≥0 := ⟨∫ z, b z,integral_nonneg hb⟩
    refine Seminorm.continuous_of_le (q := c • q) (continuous_const.mul hq) fun f ↦ ?_
    apply ((h.integrable g f).integral_le p.property).trans
    refine (integral_mono ((h.integrable g f).bound p.val p.property)
      (hi.const_mul (q f)) (he f)).trans_eq ?_
    rw [integral_const_mul,mul_comm]
    rfl

@[simp] theorem synthesis_apply (f : 𝓢(V,ℂ)) : h.synthesis g f = h.value g f := rfl

end Polynomial

end BMSZ.Analysis.Heisenberg.Kernel
