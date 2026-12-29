import CombUnipotent.Analysis.NativeRallisCompleteDoubling
import CombUnipotent.Analysis.NativeBothDuals
import CombUnipotent.Analysis.NativeTwistDual

/-! # The genuine output actions on the integral quotients of both lifts -/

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

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [ContinuousSMul ℂ E]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

namespace Family

def targetTwist (F : Family A U R s xs q) (i : Cases s xs) : UnitaryCharacter U.G :=
  ⟨(F.χ i).val.comp F.ι,(F.χ i).cont.comp F.cont,fun g ↦ (F.χ i).unit (F.ι g)⟩

def outputAction (F : Family A U R s xs q) (T : F.Iterates π B μ) (i : Cases s xs) :
    U.G →* (F.OutputSpace T i →L[ℂ] F.OutputSpace T i) :=
  (F.targetTwist i).twist ((Symplectic.target (F.d i).second).onQuotient (T i).I.left)

omit [IsTopologicalAddGroup H] in
theorem outputAction_apply (F : Family A U R s xs q) (T : F.Iterates π B μ)
    (i : Cases s xs) (g : U.G) : F.outputAction T i g = F.output T i g := rfl

end Family
namespace RallisRange
namespace Rows

variable (Z : Rows s xs q A U R)

set_option maxHeartbeats 900000 in
theorem output_cw (a : Contragredient Z.block.source π σ B)
    (T : Z.normalizedProblem.family.Iterates π B μ) (i : Cases s xs) :
    CasselmanWallach Z.block.target (Z.normalizedProblem.family.outputAction T i) := by
  have h := ((Z.doubled i).iterated_duals a (T i)).2.left
  exact h.twist (Z.normalizedProblem.family.targetTwist i)

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
