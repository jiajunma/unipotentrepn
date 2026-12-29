import CombUnipotent.Howe.SobolevDoubling
import CombUnipotent.Analysis.NativeRallisDoublingCW

/-!
# The four doubling comparisons on unitarizable sources

The closed upper image theorem now applies to the paired actions
used to construct the two compact Hilbert embeddings. This also
gives the residual quotient for the C* row.
-/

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
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer
open BMSZ.Analysis.Positive

namespace RallisRange.Rows

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (Z : Rows s xs q A U R)
  {E V : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {B : Pairing E V}
  {d : A.CoverData} (b : Contragredient d π σ B) (hg : Genuine A.native.defining π)
  {F : Form E} (hF : UnitaryForm (fun g ↦ π g) F) {μ : ℝ}
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include b hg hF hb hμ

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem theorem_7_12_unitary_all :
    let P := Z.normalizedProblem
    Nonempty (P.family.Iterates π B μ) ∧
    (∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i)) ∧
    ∃ Y, OnParabolic P π σ Y ∧
      (∀ j, P.family.IntegralData π B (P.factors.series j) (Y j)) ∧
      (P.s ≠ .Cstar → ∀ T : P.family.Iterates π B μ, P.family.InducedSum T Y) ∧
      ∀ hc : P.s = .Cstar,
        ResidualQuotient P π B μ (LowerFamily.Z P hc) (Y (SiegelFactors.first P.s)) :=
  Z.theorem_7_12_cw b (BMSZ.Howe.Sobolev.smoothPair b hF hF.space hg) hb hμ

end RallisRange.Rows
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
