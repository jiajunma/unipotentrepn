import CombUnipotent.Analysis.NativeDoubleMean
import Mathlib.MeasureTheory.Group.Prod

/-! # A spherical convolution test without a pointwise majorant for translates -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {dg : Measure G} [dg.IsMulLeftInvariant] [SigmaFinite dg]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] {dk : Measure K} [IsProbabilityMeasure dk]
  {Ξ f : G → ℝ}

/-- Average in the compact variable first. Finite integral gives
one integrable section, from which left invariance recovers the original. -/
theorem XiFormula.convolution (X : XiFormula dk Ξ)
    (hf : Continuous f) (hp : ∀ g, 0 ≤ f g)
    (hk : ∀ (k : K) (g : G), f (k * g) = f g)
    (hi : Integrable (fun g ↦ f g * Ξ g) dg) :
    Integrable (fun z : G × G ↦ f z.1 * f (z.1 * z.2) * Ξ z.2) (dg.prod dg) := by
  let F (p : (G × G) × K) := f p.1.1 * f p.1.2 * Ξ (p.1.1⁻¹ * p.2 * p.1.2)
  have hc : Continuous F := by
    unfold F
    have h := X.cont
    fun_prop
  have he (z : G × G) :
      (∫ k, ‖F (z,k)‖ ∂dk) = f z.1 * Ξ z.1 * (f z.2 * Ξ z.2) := by
    have hn (k : K) : ‖F (z,k)‖ = F (z,k) :=
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hp _) (hp _)) (X.pos _).le)
    simp_rw [hn]
    change (∫ k : K, f z.1 * f z.2 * Ξ (z.1⁻¹ * k * z.2) ∂dk) = _
    rw [integral_const_mul, X.product, X.inv]
    ring
  have hF : Integrable F ((dg.prod dg).prod dk) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun z ↦ compactMean_int
      (hc.comp (continuous_const.prodMk continuous_id)), ?_⟩
    simp_rw [he]
    exact hi.mul_prod hi
  obtain ⟨k,hk'⟩ := hF.prod_left_ae.exists
  have hmp := (MeasurePreserving.id dg).prod (measurePreserving_mul_left dg (k⁻¹ : K).val)
  have hm := hmp.integrable_comp_of_integrable hk'
  have hs := (measurePreserving_prod_mul dg dg).integrable_comp_of_integrable hm
  refine hs.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  change f z.1 * f ((k⁻¹ : K) * (z.1 * z.2)) *
      Ξ (z.1⁻¹ * k * ((k⁻¹ : K) * (z.1 * z.2))) = _
  rw [hk, mul_assoc z.1⁻¹ (k : G), Subgroup.coe_inv, mul_inv_cancel_left, inv_mul_cancel_left]

end BMSZ.Analysis.Positive
