import CombUnipotent.Analysis.HeisenbergWeylLaw

/-!
# Operator-valued Weyl averages

Both the Schwartz argument and the vector of the given representation
are variable. Each continuous seminorm has a product bound, with the
seminorm on the representation space independent of the window.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Weyl
open Heisenberg.Fourier Kernel MeasureTheory OpenCell.Frechet Filter
open OpenCell.Kernel (wt wt_one wt_pos)
open scoped SchwartzMap NNReal

variable {l : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  {P : Point l →* (F ≃L[ℂ] F)} (h : InCategory P)

theorem envelope (g : 𝓢(E l,ℂ)) (k : ℕ) :
    ∃ (r : Seminorm ℂ 𝓢(E l,ℂ)) (b : Plane l → ℝ), Continuous r ∧ Integrable b ∧
      (∀ x, 0 ≤ b x) ∧ ∀ f x, ‖amplitude g f x‖ * wt x ^ k ≤ r f * b x := by
  have hc : Kernel.Polynomial (fun x : Plane l ↦ (wt x ^ k : ℝ) • (1 : ℂ)) := by
    refine ⟨by unfold wt; fun_prop,fun p _ ↦ ⟨k,p 1,apply_nonneg _ _,fun x ↦ ?_⟩⟩
    rw [← Complex.coe_smul,map_smul_eq_mul,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (wt_pos x).le _),mul_comm]
  obtain ⟨r,b,hr,hi,hb,he⟩ := hc.envelope g (normSeminorm ℂ ℂ) continuous_norm
  refine ⟨r,b,hr,hi,hb,fun f x ↦ ?_⟩
  have h' : ‖amplitude g f x • (wt x ^ k : ℝ) • (1 : ℂ)‖ ≤ r f * b x := he f x
  simpa only [norm_smul,norm_one,mul_one,Real.norm_of_nonneg (pow_nonneg (wt_pos x).le _)]
    using h'

omit [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F] in
include h in
theorem bound (p : Seminorm ℂ F) (hp : Continuous p) :
    ∃ q : Seminorm ℂ F, Continuous q ∧ ∀ g : 𝓢(E l,ℂ),
    ∃ (r : Seminorm ℂ 𝓢(E l,ℂ)) (b : Plane l → ℝ), Continuous r ∧ Integrable b ∧
      (∀ x, 0 ≤ b x) ∧ ∀ f u x,
        p (amplitude g f x • P (displacement x) u) ≤ r f * b x * q u := by
  obtain ⟨k,q,hq,hk⟩ := growth h p hp
  refine ⟨q,hq,fun g ↦ ?_⟩
  obtain ⟨r,b,hr,hi,hb,he⟩ := envelope g k
  refine ⟨r,b,hr,hi,hb,fun f u x ↦ ?_⟩
  rw [map_smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (hk x u) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he f x) (apply_nonneg _ _)

include h in
theorem summable (g f : 𝓢(E l,ℂ)) (u : F) :
    SummableIn volume (fun x ↦ amplitude g f x • P (displacement x) u) := by
  let : (uniformity F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace F := UniformSpace.pseudoMetricSpace _
  apply SummableIn.of_bound ((amplitude_cont g f).smul (orbit_cont h u)).stronglyMeasurable
  intro p hp
  obtain ⟨q,_,hq⟩ := bound h p hp
  obtain ⟨r,b,_,hi,_,he⟩ := hq g
  exact ⟨_,(hi.const_mul (r f)).mul_const (q u),he f u⟩

variable [CompleteSpace F]

def average (g f : 𝓢(E l,ℂ)) (u : F) := (summable h g f u).integral

theorem applied (g f : 𝓢(E l,ℂ)) (u : F) (L : F →L[ℂ] ℂ) :
    Integrable (fun x ↦ amplitude g f x * L (P (displacement x) u)) ∧
      L (average h g f u) = ∫ x, amplitude g f x * L (P (displacement x) u) := by
  simpa only [average,map_smul,smul_eq_mul] using (summable h g f u).represents L

theorem estimate (p : Seminorm ℂ F) (hp : Continuous p) :
    ∃ q : Seminorm ℂ F, Continuous q ∧ ∀ g : 𝓢(E l,ℂ),
      ∃ r : Seminorm ℂ 𝓢(E l,ℂ), Continuous r ∧ ∀ f u, p (average h g f u) ≤ r f * q u := by
  obtain ⟨q,hq,hb⟩ := bound h p hp
  refine ⟨q,hq,fun g ↦ ?_⟩
  obtain ⟨r,b,hr,hi,hn,he⟩ := hb g
  let c : ℝ≥0 := ⟨∫ x, b x,integral_nonneg hn⟩
  refine ⟨c • r,continuous_const.mul hr,fun f u ↦ ?_⟩
  apply ((summable h g f u).integral_le hp).trans
  refine (integral_mono ((summable h g f u).bound p hp)
    ((hi.const_mul (r f)).mul_const (q u)) (he f u)).trans_eq ?_
  rw [integral_mul_const,integral_const_mul,mul_comm (r f)]
  rfl

variable [T2Space F]

omit [IsUniformAddGroup F] [FirstCountableTopology F] [CompleteSpace F] in
theorem dual_ext {u v : F} (he : ∀ L : F →L[ℂ] ℂ, L u = L v) : u = v := by
  by_contra hn
  obtain ⟨p,hp⟩ := (PolynormableSpace.withSeminorms ℂ F).separating_of_T1
    (u-v) (sub_ne_zero.mpr hn)
  obtain ⟨L,_,e⟩ := norming p.property (u-v)
  exact hp (by rw [← e,map_sub,he,sub_self,norm_zero])

private def synthLinear (g : 𝓢(E l,ℂ)) (u : F) : 𝓢(E l,ℂ) →ₗ[ℂ] F where
  toFun f := average h g f u
  map_add' f f' := by
    refine dual_ext fun L ↦ ?_
    rw [map_add,(applied h _ _ _ L).2,(applied h _ _ _ L).2,(applied h _ _ _ L).2,
      ← integral_add (applied h g f u L).1 (applied h g f' u L).1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have he : window g (f+f') x.1 = window g f x.1 + window g f' x.1 := by
      ext; simp [add_mul]
    simp only [amplitude,he,FourierTransform.fourier_add,add_apply,add_mul]
  map_smul' c f := by
    refine dual_ext fun L ↦ ?_
    rw [map_smul,(applied h _ _ _ L).2,(applied h _ _ _ L).2,← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have he : window g (c • f) x.1 = c • window g f x.1 := by
      ext; simp [mul_assoc]
    simp only [amplitude,he,FourierTransform.fourier_smul,smul_apply,smul_eq_mul,
      mul_assoc,RingHom.id_apply]

/-- In the second Schwartz argument the average will be an intertwiner. -/
def synthesize (g : 𝓢(E l,ℂ)) (u : F) : 𝓢(E l,ℂ) →L[ℂ] F where
  toLinearMap := synthLinear h g u
  cont := by
    apply (PolynormableSpace.withSeminorms ℂ F).continuous_of_continuous_comp
    intro p
    obtain ⟨q,_,he⟩ := estimate h p.val p.property
    obtain ⟨r,hr,hb⟩ := he g
    let c : ℝ≥0 := ⟨q u,apply_nonneg _ _⟩
    refine Seminorm.continuous_of_le (q := c • r) (continuous_const.mul hr) fun f ↦ ?_
    exact (hb f u).trans_eq (mul_comm _ _)

private def opLinear (g f : 𝓢(E l,ℂ)) : F →ₗ[ℂ] F where
  toFun u := average h g f u
  map_add' v w := by
    refine dual_ext fun L ↦ ?_
    rw [map_add,(applied h _ _ _ L).2,(applied h _ _ _ L).2,(applied h _ _ _ L).2,
      ← integral_add (applied h g f v L).1 (applied h g f w L).1]
    simp only [map_add,mul_add]
  map_smul' c u := by
    refine dual_ext fun L ↦ ?_
    rw [map_smul,(applied h _ _ _ L).2,(applied h _ _ _ L).2,← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [map_smul,smul_eq_mul,RingHom.id_apply]
    ring

def operator (g f : 𝓢(E l,ℂ)) : F →L[ℂ] F where
  toLinearMap := opLinear h g f
  cont := by
    apply (PolynormableSpace.withSeminorms ℂ F).continuous_of_continuous_comp
    intro p
    obtain ⟨q,hq,he⟩ := estimate h p.val p.property
    obtain ⟨r,_,hb⟩ := he g
    let c : ℝ≥0 := ⟨r f,apply_nonneg _ _⟩
    exact Seminorm.continuous_of_le (q := c • q) (continuous_const.mul hq) (hb f)

end BMSZ.Analysis.Heisenberg.Weyl
