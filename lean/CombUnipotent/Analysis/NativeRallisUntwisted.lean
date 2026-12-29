import CombUnipotent.Analysis.NativeRallisRanked

/-!
# Unweighted second classes and separation of the determinant terms

Remove the target determinant before reading the class of the
second quotient. Only in types C and M is a separate comparison
of the two nonnegative differences needed.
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
namespace RallisRange

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer

variable (P : SiegelProblem)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} {v : MarkedCycle}
  (r : SmoothPair P.A π σ B)
  (hb : Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B)
  (hμ : -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ)
  (hv : v ∈ fibreSpan P.s.dual (DualPart.momentDescent P.xs (P.q.1+P.q.2)) P.q)

def secondClass {π : P.A.G →* (E →L[ℂ] E)} {B : Pairing E H} {μ : ℝ}
    (T : P.family.Iterates π B μ) (i : Cases P.s P.xs) (b : MarkedCycle) : Prop :=
  P.family.D.has ((Symplectic.target (P.family.d i).second).onQuotient (T i).I.left) b

omit [FirstCountableTopology E] [T2Space E] [CompleteSpace E] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem forget_output (T : P.family.Iterates π B μ) (i : Cases P.s P.xs) (b : MarkedCycle)
    (h : secondClass P T i b) : P.family.W.has (P.family.output T i) (MYD.forget b) :=
  P.family.forgets i h

def ordinary (i : Cases P.s P.xs) : Prop := i.val.2 = false

theorem separate_terms (v : MarkedCycle) (b : Cases P.s P.xs → SYD.Cycle)
    (h : ∑ i, b i = ∑ i, predicted P v i)
    (hU : P.s = .C ∨ P.s = .M → ∀ i, b i ≤ predicted P v i) :
    (∑ i with ordinary P i, b i = ∑ i with ordinary P i, predicted P v i) ∧
      (P.s = .C ∨ P.s = .M → ∀ i, b i = predicted P v i) := by
  have he (hs : P.s = .C ∨ P.s = .M) (i) : b i = predicted P v i :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hU hs j)).mp h i (Finset.mem_univ _)
  refine ⟨?_,he⟩
  by_cases hs : P.s = .C ∨ P.s = .M
  · exact Finset.sum_congr rfl fun i _ ↦ he hs i
  have hF (i : Cases P.s P.xs) : ordinary P i := by
    unfold ordinary
    cases hi : i.val.2 with
    | false => rfl
    | true => exact (hs (switched i hi)).elim
  simpa only [hF,Finset.filter_true] using h

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
