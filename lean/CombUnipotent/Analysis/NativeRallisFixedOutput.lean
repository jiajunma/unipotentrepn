import CombUnipotent.Analysis.NativeRallisFixedSequence

/-! # Casselman–Wallach actions on all prescribed target quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis Family Family.SiegelFactors Directional
open Moment.Cycle.Stabilizer.FamilyBounds

namespace RallisRange
namespace Fixed

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Fixed s xs q A U R)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousSMul ℂ E]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

set_option maxHeartbeats 900000 in
theorem output_cw (a : Contragredient Z.block.source π σ B)
    (T : Z.family.Iterates π B μ) (i : Cases s xs) :
    CasselmanWallach Z.block.target (Z.family.outputAction T i) := by
  have h := ((Z.doubled i).iterated_duals a (T i)).2.left
  exact h.twist (Z.family.targetTwist i)

end Fixed
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
