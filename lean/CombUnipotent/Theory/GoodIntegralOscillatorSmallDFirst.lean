import CombUnipotent.Theory.GoodIntegralOscillatorCircleRallis
import CombUnipotent.Theory.SiegelBarrierInput

/-! # Compact covariance of first derivatives in the section topology -/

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


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace SmallD

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

open SiegelBarrier (Stable Simple Coefficient)

variable {R : ClassicalGroup} {L : Sections R} {V W : Submodule ℂ L.X}

theorem stable_first (hv : Stable L V) : Stable L (SiegelBarrier.first L V) := by
  intro a
  change SiegelBarrier.first L V ≤
    (SiegelBarrier.first L V).comap (L.τ a.val).toLinearMap
  apply Submodule.span_le.mpr
  rintro w ⟨x,hx,d,hd,hc,hw⟩
  apply Submodule.subset_span
  refine ⟨_,hv a x hx,fun t ↦ a.val * d t * a.val⁻¹,by simp [hd],
    (continuous_const.mul hc).mul continuous_const,fun f ↦ ?_⟩
  have he (t) : L.τ (a.val * d t * a.val⁻¹) (L.τ a.val x) = L.τ a.val (L.τ (d t) x) := by
    rw [← show L.τ (a.val * d t * a.val⁻¹ * a.val) x =
      L.τ (a.val * d t * a.val⁻¹) (L.τ a.val x) by rw [map_mul]; rfl,
      inv_mul_cancel_right,map_mul]
    rfl
  simp_rw [he]
  exact hw (f.comp (L.τ a.val))

theorem isolate (hs : Stable L V) {x y : L.X} (h : x + y ∈ V)
    {a : R.native.K} {α β : ℂ} (hx : L.τ a.val x = α • x)
    (hy : L.τ a.val y = β • y) (he : α ≠ β) : x ∈ V ∧ y ∈ V := by
  have h₁ : (α - β) • x ∈ V := by
    have hw := V.sub_mem (hs a _ h) (V.smul_mem β h)
    rw [map_add,hx,hy,smul_add,add_sub_add_right_eq_sub,← sub_smul] at hw
    exact hw
  have hx' : x ∈ V := by
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr he)] using V.smul_mem (α-β)⁻¹ h₁
  exact ⟨hx',(V.add_mem_iff_right hx').mp h⟩

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
