import CombUnipotent.Theory.GoodIntegralOscillatorSmallDFirst
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDLadder

/-! # The compact line attached to one permitted integral power -/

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

variable {x : sectionSpace P j} {m : ℤ}

def label (z : Fin 1 → ℤ) (V : Submodule ℂ (sectionSpace P j)) :=
  ∀ x ∈ V, weight P hd hk j (z 0 - 1) x

theorem spans (h : weight P hd hk j m x) :
    ∀ y ∈ ℂ ∙ x, weight P hd hk j m y := by
  intro y hy a
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [map_smul,h a,smul_comm c]

theorem stable (h : weight P hd hk j m x) : Stable (P.factors.series j) (ℂ ∙ x) := by
  intro a y hy
  rw [spans P hd hk j h _ hy a]
  exact Submodule.smul_mem _ _ hy

theorem one_le (h : x ∈ V) : ℂ ∙ x ≤ V :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)

theorem one_ne (h : x ≠ 0) : ℂ ∙ x ≠ ⊥ :=
  (ℂ ∙ x).ne_bot_iff.mpr ⟨x,Submodule.mem_span_singleton_self x,h⟩

theorem simple (h : weight P hd hk j m x) (hx : x ≠ 0) :
    Simple (P.factors.series j) (ℂ ∙ x) := by
  refine ⟨stable P hd hk j h,inferInstance,one_ne P j hx,?_⟩
  intro W hw _ hn
  obtain ⟨w,hw',hw0⟩ := W.ne_bot_iff.mp hn
  apply one_le P j
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hw hw')
  have hcn : c ≠ 0 := fun e ↦ hw0 (hc.symm.trans (by rw [e,zero_smul]))
  rw [← hc] at hw'
  simpa only [inv_smul_smul₀ hcn] using W.smul_mem c⁻¹ hw'

theorem line_eq (hV : Simple (P.factors.series j) V) (hx : x ∈ V)
    (h : weight P hd hk j m x) (hn : x ≠ 0) : V = ℂ ∙ x := by
  have hw := one_le P j hx
  exact le_antisymm (hV.simple _ hw (stable P hd hk j h)
    (one_ne P j hn)) hw

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
