import CombUnipotent.Theory.GoodIntegralOscillatorTubePath

/-! # The compact and defining matrix conditions imply the scalar series bound -/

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
open scoped Matrix
open SiegelLength (plane)
open SiegelGraph (Tangent)

namespace Adapted
variable {D : Picture B n} (E : D.Adapted)

theorem arcs (hs : Setup s xs q) (hc : s = .Cstar) (hr : xs.sum = 2*n)
    (hψ : u.frame.native.Natural ψ) (h : ∀ i c, Nonempty (E.Blocks i c)) : D.Arcs :=
  fun i c ↦ ⟨E.arc (h i c).some hc (normalization hs hc hr hψ)⟩

end Adapted
end Picture

open SiegelResidual (chart)
variable (P : SiegelProblem)

def DefiningData : Prop :=
  P.s = .Cstar ∧ ∃ D : Picture (chart P.factors) (P.xs.sum / 2),
    Nonempty D.Types ∧ D.Congruences ∧ ∃ E : D.Adapted, ∀ i c, Nonempty (E.Blocks i c)

theorem graph_data (h : DefiningData P) : GraphData P := by
  obtain ⟨hc,D,ht,hk,E,he⟩ := h
  exact ⟨hc,D,ht,hk,E.arcs P.setup hc (SiegelTube.parameter P hc).2 (P.factors.natural _) he⟩

theorem defining_bounds (h : DefiningData P) : SiegelLength.Bounds P :=
  graph_bounds P (graph_data P h)

end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
