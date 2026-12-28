import CombUnipotent.Theory.GoodIntegralOscillatorSmallDLine

/-! # The two infinitesimal terms belong separately to the derivative span -/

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

variable (P : SiegelProblem) (hd : P.s = .D) (hk : P.xs.sum = 2)

variable (j : Characters P.s)

open SiegelBarrier (Stable Simple Coefficient)
variable {V W : Submodule ℂ (sectionSpace P j)}

include hd hk

theorem incompatible (m : ℤ) : ∃ a : P.R.native.K,
    character P hd hk a ^ (m+2) ≠ character P hd hk a ^ (m-2) := by
  obtain ⟨z,hz,hz'⟩ := Circle.square_root Complex.norm_I
  obtain ⟨a,ha⟩ := onto P hd hk hz
  refine ⟨a,?_⟩
  have hn : z ≠ 0 := right_ne_zero_of_mul_eq_one hz
  rw [ha,zpow_add₀ hn,zpow_sub₀ hn,div_eq_mul_inv]
  apply mt (mul_left_cancel₀ (zpow_ne_zero m hn))
  rw [show z ^ (2:ℤ) = I by norm_cast]
  intro h
  have he := mul_inv_cancel₀ Complex.I_ne_zero
  rw [← h,Complex.I_mul_I] at he
  norm_num at he

theorem separate {m : ℤ} {x y w : sectionSpace P j}
    (hV : Simple (P.factors.series j) V)
    (hx : mode P hd hk j m x) (hxV : x ∈ V)
    (hy : mode P hd hk j (m+2) y) (hw : mode P hd hk j (m-2) w) :
    (-((m:ℂ)+1)) • y ∈ SiegelBarrier.first (P.factors.series j) V ∧
      ((m:ℂ)-1) • w ∈ SiegelBarrier.first (P.factors.series j) V := by
  let S := SiegelBarrier.first (P.factors.series j) V
  have hu : (((m:ℂ)+1)/2) • y + ((1-(m:ℂ))/2) • w ∈ S :=
    Submodule.subset_span ⟨x,hxV,axis P,(direction P hd).zero,(direction P hd).cont,
      derivative P hd hk j hx hy hw⟩
  obtain ⟨a,he⟩ := incompatible P hd hk m
  obtain ⟨hu₁,hu₂⟩ := isolate (stable_first hV.stable) hu (a := a) (by
    rw [map_smul,eigen P hd hk j hy a,smul_comm]) (by
    rw [map_smul,eigen P hd hk j hw a,smul_comm]) he
  have h₁ := S.smul_mem (-2:ℂ) hu₁
  have h₂ := S.smul_mem (-2:ℂ) hu₂
  rw [smul_smul,show -2 * (((m:ℂ)+1)/2) = -((m:ℂ)+1) by ring] at h₁
  rw [smul_smul,show -2 * ((1-(m:ℂ))/2) = (m:ℂ)-1 by ring] at h₂
  exact ⟨h₁,h₂⟩

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
