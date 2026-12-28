import CombUnipotent.Theory.GoodIntegralOscillatorQuatLines

/-! # Radial transitions on the scalar lines of the specified large group -/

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

namespace Quat

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

open SiegelResidual (chart)
open SiegelBarrier (Simple)
variable (P : SiegelProblem) (hc : P.s = .Cstar)

include hc in
theorem registered (m : ℤ) : let r := P.xs.sum / 2
    ∃ V, Simple (SiegelResidual.factor P.factors) V ∧
      (∀ v ∈ V, SiegelSteps.OnLine (SiegelResidual.factor P.factors)
        (SiegelFourier.power (det P.R) m) v) ∧
      let W := traces (chart P.factors) (SiegelBarrier.first _ V)
      (m ≠ -(r:ℤ) → wave ((r:ℤ) * m + 1) ∈ W) ∧
      (m ≠ r → wave ((r:ℤ) * m - 1) ∈ W) := by
  obtain ⟨hp,hr⟩ := SiegelTube.parameter P hc
  obtain ⟨x,hx⟩ := modes (chart P.factors) hc (P.factors.natural _) m
  have hV := simple (chart P.factors) hx
  exact ⟨ℂ ∙ x,hV,acts (chart P.factors) hx,first_hits (chart P.factors) P.setup hc hr
    (P.factors.natural _) hp hV.stable hx (Submodule.mem_span_singleton_self x)⟩

end Quat
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
