import CombUnipotent.Theory.GoodIntegralOscillatorSmallDIsolate
import CombUnipotent.Theory.GoodIntegralOscillatorSmallDFourier

/-! # Both directions of the Lee–Zhu edge from the explicit differential -/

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

variable {x y : Fin 1 → ℤ}
  (hV : Simple (P.factors.series j) V) (hx : label P hd hk j x V)
  (hW : Simple (P.factors.series j) W) (hy : label P hd hk j y W)

include hV hx in
theorem canonical :
    ∃ e ∈ V, mode P hd hk j (x 0 - 1) e := by
  obtain ⟨v,hv,hv'⟩ := V.ne_bot_iff.mp hV.nonzero
  have he := hx v hv
  obtain ⟨e,hw⟩ := exists_mode P hd hk j (occurs P hd hk j he hv')
  refine ⟨e,?_,hw⟩
  rw [SiegelTypes.line (P.factors.normalized j)
    (ω := SiegelFourier.power (character P hd hk) (x 0 - 1)) he (eigen P hd hk j hw) hv']
  exact V.smul_mem _ hv

include hV hx hW hy

theorem edge (i : Fin 1) (h : y i = x i + 2 ∨ x i = y i + 2) :
    Coefficient (P.factors.series j) V W (SiegelBarrier.rate i x y) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨u,hu,he⟩ := canonical P hd hk j hV hx
  obtain ⟨v,hv,hw⟩ := canonical P hd hk j hW hy
  refine ⟨v,hv,nonzero P hd hk j hw,?_⟩
  have hp := occurs P hd hk j (hx u hu) (nonzero P hd hk j he)
  rcases h with ht|ht
  · obtain ⟨w,ha⟩ := exists_mode P hd hk j (m := x 0 - 1 - 2) (by omega)
    rw [show y 0 - 1 = x 0 - 1 + 2 by omega] at hw
    have hr : (SiegelBarrier.rate 0 x y : ℂ) = -(((x 0 - 1 : ℤ):ℂ)+1) := by
      simp [SiegelBarrier.rate,ht]
    rw [hr]
    exact (separate P hd hk j hV he hu hw ha).1
  obtain ⟨w,ha⟩ := exists_mode P hd hk j (m := x 0 - 1 + 2) (by omega)
  rw [show y 0 - 1 = x 0 - 1 - 2 by omega] at hw
  have hr : (SiegelBarrier.rate 0 x y : ℂ) = ((x 0 - 1 : ℤ):ℂ)-1 := by
    have hn : y 0 ≠ x 0 + 2 := by omega
    simp [SiegelBarrier.rate,hn]
    ring
  rw [hr]
  exact (separate P hd hk j hV he hu ha hw).2

end SmallD
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
