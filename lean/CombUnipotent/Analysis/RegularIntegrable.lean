import CombUnipotent.Analysis.RegularCoeff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuity and absolute integrability of compact regular coefficients

The compact supports of the two vectors bound the entire two-variable
integrand before any change of order of integration.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {f h : G → ℂ}

theorem regCoeff_continuous (hf : Continuous f ∧ HasCompactSupport f)
    (hh : Continuous h ∧ HasCompactSupport h) : Continuous (regCoeff dg f h) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support
    (f := fun g x ↦ star (f x) * h (g⁻¹ * x)) (show IsCompact (tsupport f) from hf.2)
  · refine Continuous.continuousOn ?_
    exact (hf.1.comp continuous_snd).star.mul
      (hh.1.comp (continuous_fst.inv.mul continuous_snd))
  · intro g x _ hx
    have h₀ : f x = 0 := not_ne_iff.mp fun he ↦ hx (subset_closure he)
    simp [h₀]

omit [BorelSpace G] [dg.IsHaarMeasure] in
theorem regCoeff_support (hf : HasCompactSupport f) (hh : HasCompactSupport h) :
    HasCompactSupport (regCoeff dg f h) := by
  apply HasCompactSupport.intro
    ((hf.prod hh).image (show Continuous fun z : G × G ↦ z.1 * z.2⁻¹ by fun_prop))
  intro g hg
  suffices he : (fun x ↦ star (f x) * h (g⁻¹ * x)) = (fun _ : G ↦ (0 : ℂ)) by
    rw [regCoeff,he,integral_zero]
  funext x
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : h (g⁻¹ * x) = 0
  · simp [hy]
  exact (hg ⟨(x,g⁻¹*x),⟨subset_closure hx,subset_closure hy⟩,by group⟩).elim

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  (π : Action G P) (hπ : ∀ z, Continuous (fun g ↦ π g z))

include hπ in
theorem regular_integrable (u v : P) (hf : Continuous f ∧ HasCompactSupport f)
    (hh : Continuous h ∧ HasCompactSupport h) :
    Integrable (fun g ↦ coeff π u v g * regCoeff dg f h g) dg :=
  ((continuous_const.inner (hπ v)).mul (regCoeff_continuous dg hf hh)).integrable_of_hasCompactSupport
    (regCoeff_support dg hf.2 hh.2).mul_left

include hπ in
theorem regular_pair_integrable [SecondCountableTopology G] (u v : P) (hf : Continuous f ∧ HasCompactSupport f)
    (hh : Continuous h ∧ HasCompactSupport h) :
    Integrable (fun z : G × G ↦ coeff π u v z.1 * (star (f z.2) * h (z.1⁻¹ * z.2)))
      (dg.prod dg) := by
  have hc : Continuous (coeff π u v) := continuous_const.inner (hπ v)
  apply ((hc.comp continuous_fst).mul ((hf.1.comp continuous_snd).star.mul
    (hh.1.comp (continuous_fst.inv.mul continuous_snd)))).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro
    ((hf.2.prod hh.2).image (show Continuous fun z : G × G ↦ (z.1 * z.2⁻¹,z.1) by fun_prop))
  rintro ⟨g,x⟩ hg
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : h (g⁻¹ * x) = 0
  · simp [hy]
  exact (hg ⟨(x,g⁻¹*x),⟨subset_closure hx,subset_closure hy⟩,by
    change (x * (g⁻¹*x)⁻¹,x) = (g,x)
    congr 1
    group⟩).elim

end BMSZ.Analysis.Positive
