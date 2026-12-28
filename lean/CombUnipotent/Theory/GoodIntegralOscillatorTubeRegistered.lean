import CombUnipotent.Theory.GoodIntegralOscillatorTubeSpectrum

/-! # The polynomial compact model on the registered large group -/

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


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

variable (P : SiegelProblem)

def Registered : Prop :=
  P.s = .Cstar ∧ Nonempty (CompactModel (SiegelResidual.chart P.factors) (P.xs.sum / 2))

theorem transitions (h : Registered P) : SiegelTube.Transitions P :=
  ⟨h.1,h.2.map CompactModel.spectrum⟩

theorem bounds (h : Registered P) : SiegelLength.Bounds P :=
  SiegelTube.bounds P (transitions P h)

theorem rallis (h : Registered P) (c : CW.ClosedRange) (e : LowerFamily.Tests P h.1) :
    P.Rallis :=
  SiegelTube.rallis P (transitions P h) c e

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
