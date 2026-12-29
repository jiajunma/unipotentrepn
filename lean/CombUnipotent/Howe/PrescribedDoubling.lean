import CombUnipotent.Howe.PrescribedInduction
import CombUnipotent.Analysis.NativeRallisDoublingCW
import CombUnipotent.Analysis.NativeRallisRealTheorem

/-!
# Iterated theta integrals with a fixed Hilbert source map

Use exactly the represented bilinear form for the successive
integrals, the induced sum and the residual quotient. The marked
source and real induction hypotheses of Lemma 10.6 are explicit.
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
  {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {j : E →L[ℂ] Q} (hi : Function.Injective j) (hd : DenseRange j)
  (hc : RallisRange.SourceNorms.ExactCost π (Analysis.OpenCell.Closure.normA j)) {μ : ℝ}
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include b hg hi hd hc hb hμ

open BMSZ.Howe.Prescribed

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem theorem_7_12_prescribed :
    let J := realized j (BMSZ.Howe.Prescribed.dual b hi hd hc)
    let P := Z.normalizedProblem
    Nonempty (P.family.Iterates π J μ) ∧
    (∀ (T : P.family.Iterates π J μ) i, P.family.Doubled i (T i)) ∧
    ∃ Y, OnParabolic P π σ Y ∧
      (∀ i, P.family.IntegralData π J (P.factors.series i) (Y i)) ∧
      (P.s ≠ .Cstar → ∀ T : P.family.Iterates π J μ, P.family.InducedSum T Y) ∧
      ∀ he : P.s = .Cstar,
        ResidualQuotient P π J μ (LowerFamily.Z P he) (Y (SiegelFactors.first P.s)) := by
  rw [realized_eq]
  exact Z.theorem_7_12_cw b (BMSZ.Howe.Prescribed.pair b hi hd hc hg) hb hμ

theorem lemma_10_6_prescribed {v : MarkedCycle}
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : onOrbit (Z.normalizedProblem.family.phase Z.normalizedProblem.factors.k).source
      (DualPart.momentDescent xs (q.1+q.2)) π v) (w : Z.RealInduction π σ) :
    let J := realized j (BMSZ.Howe.Prescribed.dual b hi hd hc)
    let P := Z.normalizedProblem
    (∃ r t, P.family.Measurements π J μ v r t ∧ SectionTen.Equalities s xs q v r t) ∧
      P.family.Outputs π J μ v ∧ Nonempty (P.family.Iterates π J μ) ∧
      ∀ (T : P.family.Iterates π J μ) i, P.family.Doubled i (T i) := by
  rw [realized_eq]
  exact Z.marked_real (BMSZ.Howe.Prescribed.pair b hi hd hc hg) hb hμ hv ⟨b.left.admits,a⟩ w
    (RallisRange.decomposition Z.normalizedProblem).2

end RallisRange.Rows
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
