import CombUnipotent.Analysis.SharpSquare
import CombUnipotent.Analysis.SharpRotates

/-! # Positive square roots that invert exactly under the lifted Cartan involution -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open ClassicalSpace Symplectic Symplectic.Two Heisenberg
open Module

variable {G : Type*} [Group G] {S : Signature} {s : G → Coord S.rank} {X : Defining S s}

theorem square_fibre (A : Standard X) {x y : G} (h : X.data.rep x = X.data.rep y) :
    x*x = y*y := by
  by_cases hm : S.kind = .M
  · by_cases he : x = y
    · rw [he]
    have h₁ : X.data.rep (x*y⁻¹) = 1 := by rw [map_mul,map_inv,h,mul_inv_cancel]
    have h₂ : X.data.rep (x⁻¹*y) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
    have hn₁ : x*y⁻¹ ≠ 1 := fun hl ↦ he (mul_inv_eq_one.mp hl)
    have hn₂ : x⁻¹*y ≠ 1 := fun hl ↦ he (inv_mul_eq_one.mp hl)
    have hx := A.line.deck_eq hm h₁ h₂ ((A.line.deck hm h₁ hn₁).trans (A.line.deck hm h₂ hn₂).symm)
    calc
      _ = x * (x*y⁻¹) * y := by group
      _ = _ := by rw [hx]; group
  · rw [A.faithful hm h]

def AxisFactor (X : Defining S s) (x : G) : Prop :=
  X.space.inverter * X.data.rep x * X.space.inverter⁻¹ = (X.data.rep x)⁻¹ ∧
  Nonempty (PositiveDiagonal (X.data.rep x) (finrank ℂ X.V)) ∧
  ∃ k ∈ Kernel.compact X.data.rep, k*x*k⁻¹ = x⁻¹

theorem axis_factor (A : Standard X) (g : G) :
    ∃ k ∈ Kernel.compact X.data.rep, ∃ x, g = k * (x*x) ∧ AxisFactor X x := by
  obtain ⟨k,hk,t,hg,hi,⟨d⟩⟩ := square A.onto g
  obtain ⟨u,hu⟩ := A.onto (d.power (1/2))
  have he : X.data.rep (u*u) = X.data.rep t := by rw [map_mul,hu,d.power_square]
  obtain ⟨w,hw⟩ := A.onto X.space.inverter
  have hc : w ∈ Kernel.compact X.data.rep := by
    change (X.data.rep w).val ∈ X.space.compactGroup
    rw [hw]
    exact X.space.inverter_compact
  have hw' : X.data.rep (w*u*w⁻¹) = X.data.rep u⁻¹ := by
    rw [map_mul,map_mul,map_inv,hw,map_inv,hu,d.power_conj hi]
  refine ⟨k,hk,u*u,by rw [square_fibre A he,hg],?_,?_,w,hc,?_⟩
  · rwa [he]
  · rw [he]
    exact ⟨d⟩
  rw [show w*(u*u)*w⁻¹ = w*u*w⁻¹ * (w*u*w⁻¹) by
    simp only [mul_assoc, inv_mul_cancel_left],
    square_fibre A hw',mul_inv_rev]

end BMSZ.Analysis.Sharp
