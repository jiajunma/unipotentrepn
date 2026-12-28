import CombUnipotent.Theory.WavefrontExponentialRadical

/-! # The modular square root and the exponential half-density -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace ExponentialFibre

def density (u : ℝ) : ℂ := (Real.sqrt u : ℂ)⁻¹

theorem half_density {δ a b : ℝ} {r : ℝ≥0} (hδ : 0 < δ) (ha : 0 ≤ a)
    (hr : 0 < r) (h : b = δ * a * (r : ℝ)^2) :
    (Real.sqrt δ : ℂ) * (density b * r) = density a := by
  have hd : (Real.sqrt δ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hδ).ne'
  have he : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold density
  rw [h,Real.sqrt_mul (mul_nonneg hδ.le ha),Real.sqrt_sq r.coe_nonneg,
    Real.sqrt_mul hδ.le,Complex.ofReal_mul,Complex.ofReal_mul]
  rw [mul_inv,mul_inv]
  change _ * (_ * (r : ℂ)⁻¹ * r) = _
  rw [mul_assoc _ (r : ℂ)⁻¹,inv_mul_cancel₀ he, mul_one,← mul_assoc, mul_inv_cancel₀ hd,one_mul]

end ExponentialFibre

end BMSZ.Theory.WavefrontRow.Incidence.Germs
