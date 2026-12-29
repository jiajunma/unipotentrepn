import CombUnipotent.Analysis.NativeRallisDetection
import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedDetect

/-!
# Detection of continuous matrix coefficients by the common test space

The argument first removes left compact finiteness using the local order
zero bound. It then uses a bump on a single sheet of the covering.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke
attribute [local instance] locally σfinite

variable {c : R.G → ℂ} (hc : Continuous c)

include hc in
theorem test_integrable (f : testFunctions R.G) :
    Integrable (fun g ↦ f.val g * c g) R.dg :=
  (f.prop.2.continuous.mul hc).integrable_of_hasCompactSupport f.prop.1.mul_right

def pairing (hc : Continuous c) : testFunctions R.G →ₗ[ℂ] ℂ where
  toFun f := ∫ g, f.val g * c g ∂R.dg
  map_add' f g := by
    simp only [Submodule.coe_add,Pi.add_apply,add_mul]
    exact integral_add (test_integrable hc f) (test_integrable hc g)
  map_smul' z f := by
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      mul_assoc,integral_const_mul,RingHom.id_apply]

theorem coefficient_bound : OrderZero (pairing hc) := by
  intro S hS
  let a := S.indicator (fun x ↦ ‖c x‖)
  have ha : Integrable a R.dg := by
    rw [integrable_indicator_iff hS.measurableSet]
    exact (hc.continuousOn.integrableOn_compact hS).norm
  refine ⟨∫ x, a x ∂R.dg,integral_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _)),
    fun f C _ hs hb ↦ ?_⟩
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (ha.const_mul C)
  exact Filter.Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ S
    · rw [norm_mul,show a x = ‖c x‖ from Set.indicator_of_mem hx _]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    have hz : f.val x = 0 := by by_contra hn; exact hx (hs hn)
    rw [hz,zero_mul,norm_zero,show a x = 0 from Set.indicator_of_notMem hx _,mul_zero]

include hc in
theorem separates_one (d : R.CoverData)
    (hz : ∀ f : tests R, (∫ g, f.val g * c g ∂R.dg) = 0) : c 1 = 0 := by
  have he : pairing hc = 0 :=
    detect_zero (coefficient_bound hc) (LinearMap.ext hz)
  by_contra hn
  obtain ⟨f,hf⟩ := detect_one d hc hn
  exact hf (DFunLike.congr_fun he f)

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
