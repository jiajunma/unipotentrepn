import CombUnipotent.Analysis.CHHMatrix

/-! # Polarization of almost square-integrable diagonal coefficients -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory
open scoped InnerProductSpace

variable {G Q : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {dg : Measure G} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {S : Submodule ℂ Q}

/-- Complex polarization for the sesquilinear form at each fixed group
element. No Hermitian symmetry is assumed. -/
theorem mixed (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (h : ∀ y : S, ∀ p : ℝ, 2 < p → Integrable (fun g ↦ ‖coeff τ y y g‖ ^ p) dg)
    (x y : S) (p : ℝ) (hp : 2 < p) : Integrable (fun g ↦ ‖coeff τ x y g‖ ^ p) dg := by
  have h₀ : 0 < p := by linarith
  have hp' := (ENNReal.ofReal_pos.mpr h₀).ne'
  let d := fun z : S ↦ coeff τ z z
  have hd (z : S) : MemLp (d z) (ENNReal.ofReal p) dg := by
    have hc : Continuous (d z) := continuous_const.inner (hτ z)
    rw [← integrable_norm_rpow_iff hc.aestronglyMeasurable hp' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal h₀.le]
    exact h z p hp
  have ht := (((hd (x+y)).sub (hd (x-y))).sub
    (((hd (x+Complex.I • y)).sub (hd (x-Complex.I • y))).const_mul Complex.I)).const_mul
      (4 : ℂ)⁻¹
  have hm : MemLp (coeff τ x y) (ENNReal.ofReal p) dg := by
    refine ht.ae_eq (ae_of_all _ fun g ↦ ?_)
    simp only [Pi.sub_apply,d,coeff,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,
      map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_smul_right,Complex.conj_I]
    linear_combination (-(1:ℂ)/2 * ⟪(x : Q),τ g y⟫_ℂ + 1/2 * ⟪(y : Q),τ g x⟫_ℂ) *
      Complex.I_sq
  simpa only [ENNReal.toReal_ofReal h₀.le] using
    hm.integrable_norm_rpow hp' ENNReal.ofReal_ne_top

end BMSZ.Analysis.Positive.CHH
