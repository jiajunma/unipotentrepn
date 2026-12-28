import CombUnipotent.Theory.GoodIntegralOscillatorSmallDEdge

/-! # The rank-one symplectic Lee–Zhu spectrum in the registered scalar series -/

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

def spectrum : SiegelBarrier.Spectrum (P.factors.series j) 1 (offset P j) where
  label := label P hd hk j
  classify V := classify P hd hk j
  character r := ⟨SiegelFourier.power (character P hd hk)
    ((SiegelBarrier.scalar 1 (offset P j) r) 0 - 1),fun _ h ↦ h⟩
  transition x y _ hy i h _ V hV hx := by
    have hp : (y 0 - 1 + 1) % 2 = offset P j % 2 := by
      rw [sub_add_cancel]
      exact hy.parity 0
    obtain ⟨v,hv⟩ := exists_mode P hd hk j hp
    have he := eigen P hd hk j hv
    have hW := simple P hd hk j he (nonzero P hd hk j hv)
    have hl : label P hd hk j y (ℂ ∙ v) := spans P hd hk j he
    exact ⟨_,hW,hl,edge P hd hk j hV hx hW hl i h,
      edge P hd hk j hW hl hV hx i h.symm⟩

include hd hk

theorem transitions : SiegelBarrier.Transitions P := by
  intro i
  let α := if P.factors.ψ i = 1 then (0:ℕ) else 2
  refine ⟨α,.inr ⟨hd,rfl⟩,?_⟩
  have ha : P.xs.sum - 1 = 1 := by omega
  have he : (1 + α + 1) / 2 = offset P i := by
    unfold α offset
    split <;> decide
  rw [ha,he]
  exact ⟨spectrum P hd hk i⟩

theorem bounds : SiegelLength.Bounds P :=
  SiegelBarrier.bounds P (transitions P hd hk)

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
