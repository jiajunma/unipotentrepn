import CombUnipotent.Theory.GoodIntegralOscillatorTubeFirst

/-! # The scalar series requires only compact types and graph coordinates -/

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
open Fischer.Motion
namespace Picture
variable (D : Picture B n)
open Fischer.Variation
open Analysis.OpenCell.Compact
open Complex (I)
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

def compactModel (hψ : u.frame.native.Natural ψ) (T : D.Types)
    (h : D.Congruences) (g : D.Arcs) : CompactModel B n :=
  ⟨D,T,D.congruence_rows h,D.graph_boosts hψ g⟩

end Picture

variable (P : SiegelProblem)
open SiegelResidual (chart)

def GraphData : Prop :=
  P.s = .Cstar ∧ ∃ D : Picture (chart P.factors) (P.xs.sum / 2),
    Nonempty D.Types ∧ D.Congruences ∧ D.Arcs

theorem register (h : GraphData P) : Registered P := by
  obtain ⟨hc,D,⟨T⟩,hk,hg⟩ := h
  exact ⟨hc,⟨D.compactModel (P.factors.natural _) T hk hg⟩⟩

theorem graph_bounds (h : GraphData P) : SiegelLength.Bounds P :=
  bounds P (register P h)

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
