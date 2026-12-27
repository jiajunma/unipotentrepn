import CombUnipotent.Analysis.RegularCoeff
import Mathlib.MeasureTheory.Group.Integral

/-!
# The Schur estimate for a positive spherical function

Only the product formula for the spherical function and bi-invariance
under the compact subgroup enter this calculation.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] {Ξ : G → ℝ}

/-- The spherical-function input for a regular coefficient estimate. -/
structure XiFormula {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} [MeasurableSpace K] (dk : Measure K) (Ξ : G → ℝ) : Prop where
  pos : ∀ g, 0 < Ξ g
  cont : Continuous Ξ
  left : ∀ (k : K) x, Ξ ((k : G) * x) = Ξ x
  inv : ∀ g, Ξ g⁻¹ = Ξ g
  product : ∀ g x, (∫ k : K, Ξ (g * k * x) ∂dk) = Ξ g * Ξ x

/-- Squared norm of a regular vector. -/
def energy (dg : Measure G) (f : G → ℂ) : ℝ := ∫ g, ‖f g‖ ^ 2 ∂dg

theorem energy_nonneg {G : Type*} [MeasurableSpace G] (dg : Measure G) (f : G → ℂ) : 0 ≤ energy dg f :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

namespace XiFormula

/-- The two terms in the elementary weighted inequality for an overlap. -/
def weight (Ξ : G → ℝ) (f : G → ℂ) (g x : G) := ‖f x‖ ^ 2 / Ξ x * Ξ (g * x)

def cost (dg : Measure G) (Ξ : G → ℝ) (f : G → ℂ) (g : G) :=
  ∫ x, weight Ξ f g x ∂dg

variable (X : XiFormula dk Ξ) {f h : G → ℂ}
include X

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk] in
theorem integrable (dg : Measure G) [dg.IsHaarMeasure]
    (hf : Continuous f ∧ HasCompactSupport f) (g : G) :
    Integrable (weight Ξ f g) dg := by
  have hc : Continuous (weight Ξ f g) :=
    ((hf.1.norm.pow 2).div X.cont fun x ↦ (X.pos x).ne').mul
      (X.cont.comp (continuous_const.mul continuous_id))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := tsupport f) hf.2
  intro x hx
  have h₀ : f x = 0 := not_ne_iff.mp fun h ↦ hx (subset_closure h)
  simp [weight,h₀]

omit [T2Space G] [LocallyCompactSpace G] in
theorem product_integrable (dg : Measure G) [dg.IsHaarMeasure]
    (hf : Continuous f ∧ HasCompactSupport f) (g : G) :
    Integrable (fun z : K × G ↦ weight Ξ f (g * z.1) z.2) (dk.prod dg) := by
  have hc : Continuous (fun z : K × G ↦ weight Ξ f (g * z.1) z.2) := by
    unfold weight
    refine (((hf.1.comp continuous_snd).norm.pow 2).div
      (X.cont.comp continuous_snd) (fun z ↦ (X.pos z.2).ne')).mul (X.cont.comp ?_)
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_univ.prod (show IsCompact (tsupport f) from hf.2))
  intro x hx
  have h₀ : f x.2 = 0 := not_ne_iff.mp fun h ↦ hx ⟨Set.mem_univ _,subset_closure h⟩
  simp [weight,h₀]

omit [T2Space G] in
theorem mean (dg : Measure G) [dg.IsHaarMeasure]
    (hf : Continuous f ∧ HasCompactSupport f) (g : G) :
    Integrable (fun k : K ↦ cost dg Ξ f (g*k)) dk ∧
    (∫ k : K, cost dg Ξ f (g*k) ∂dk) = energy dg f * Ξ g := by
  have hi := X.product_integrable dg hf g
  refine ⟨hi.integral_prod_left,?_⟩
  unfold cost energy
  rw [integral_integral_swap (f := fun k : K ↦ weight Ξ f (g*k)) hi,← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  simp only [weight,integral_const_mul,X.product]
  field_simp [(X.pos x).ne']

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk] in
theorem cost_left (dg : Measure G) (f : G → ℂ) (k : K) (g : G) :
    cost dg Ξ f ((k : G)*g) = cost dg Ξ f g := by
  simp only [cost,weight,mul_assoc,X.left]

omit X in
theorem young {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (s t : ℝ) :
    s * t ≤ (s^2/u*v + t^2/v*u)/2 := by
  field_simp
  nlinarith [sq_nonneg (s*v-t*u)]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk] in
/-- Splitting the overlap into two integrable terms permits compact
averaging without a pointwise K-finiteness hypothesis. -/
theorem regCoeff_le (dg : Measure G) [dg.IsHaarMeasure]
    (hf : Continuous f ∧ HasCompactSupport f) (hh : Continuous h ∧ HasCompactSupport h) (g : G) :
    ‖regCoeff dg f h g‖ ≤ (cost dg Ξ f g⁻¹ + cost dg Ξ h g)/2 := by
  have ha := X.integrable dg hf g⁻¹
  have hb := (X.integrable dg hh g).comp_mul_left g⁻¹
  unfold cost
  rw [← integral_mul_left_eq_self (weight Ξ h g) g⁻¹,← integral_add ha hb,← integral_div]
  apply norm_integral_le_of_norm_le ((ha.add hb).div_const _)
  refine Eventually.of_forall fun x ↦ ?_
  simp only [norm_mul,norm_star,weight,mul_inv_cancel_left]
  exact young (X.pos x) (X.pos (g⁻¹*x)) _ _

end XiFormula
end BMSZ.Analysis.Positive
