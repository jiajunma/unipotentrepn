import CombUnipotent.Theory.GoodIntegralOscillatorRegular

/-! # Smooth representability is automatic on the endpoint line -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open RootDensity ActualMargins ClassicalSpace CompactFrame

namespace Opposite

variable {S T R : ClassicalGroup} {l m : ℕ}

namespace Pair

variable {W G : Type*} [Group G] [MeasurableSpace G]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {b : G →* (W →L[ℂ] W)} {H : Positive.Form W}
  (μ : Measure G) (test : Set (G → ℂ))

theorem line (e : W ≃L[ℂ] ℂ) (h : UnitaryForm (fun g ↦ b g) H) :
    Regular μ test b H := by
  intro f _ L
  let u := e.symm 1
  have hz : e u = 1 := e.apply_symm_apply _
  have hn : u ≠ 0 := by intro h; simp [h] at hz
  have hp : H u u ≠ 0 := by
    intro he
    have hh := h.positive u hn
    simp [he] at hh
  let c := ∫ g, f g * L (b g⁻¹ u) ∂μ
  let v := conj (c / H u u) • u
  have hv : H v u = c := by
    unfold v
    rw [map_smulₛₗ H,LinearMap.smul_apply,starRingEnd_self_apply,
      smul_eq_mul,div_mul_cancel₀ _ hp]
  refine ⟨v,fun x ↦ ?_⟩
  have hx : e x • u = x := by
    apply e.injective
    rw [map_smul,hz,smul_eq_mul,mul_one]
  have he : ∀ g, f g * L (b g⁻¹ x) = e x * (f g * L (b g⁻¹ u)) := by
    intro g
    conv => lhs; rw [← hx,map_smul,map_smul,smul_eq_mul]
    rw [mul_left_comm]
  simp_rw [he]
  rw [integral_const_mul]
  change H v x = e x * c
  rw [← hv,← smul_eq_mul,← map_smul,hx]

end Pair
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
