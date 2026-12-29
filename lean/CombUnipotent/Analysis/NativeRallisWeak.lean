import CombUnipotent.Analysis.NativeRallisResidual
import CombUnipotent.Analysis.NativeRallisProjected

/-!
# The ordinary sum and the two character tests in Lemma 10.6

Use the upper comparisons for full lifts only in the types with a
second determinant test. The lower row uses the filtered comparison.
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

include r hb hμ hv in
theorem lemma_10_6 (a : sourceClass P π v) (w : ParabolicTransfer P π σ)
    (d : P.Rallis) (h : ∀ hc, Strict P (LowerFamily.Z P hc))
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))))
    (T : P.family.Iterates π B μ)
    (b : Cases P.s P.xs → MarkedCycle) (hx : ∀ i, secondClass P T i (b i))
    (hg : P.s = .C ∨ P.s = .M → P.family.UpperBounds π B μ v) :
    (∑ i with ordinary P i, MYD.forget (b i) =
        ∑ i with ordinary P i, predicted P v i) ∧
      (P.s = .C ∨ P.s = .M → ∀ i, MYD.forget (b i) = predicted P v i) := by
  have he (i) := forget_output P T i (b i) (hx i)
  refine separate_terms P v (fun i ↦ MYD.forget (b i)) ?_ ?_
  · by_cases hc : P.s = .Cstar
    · exact sum_residual P r hb hμ hv (ranks _ a) a w hc (h hc) hA T _ he
    exact sum_direct P r hb hμ hv (ranks _ a) w d hc T _ he
  intro hs i
  obtain ⟨c,hu,hl⟩ := projected_bound P r hb hμ hv T i (hg hs)
  rwa [P.family.D.unique (hx i) hu]

include r hb hμ hv in
theorem witnessed_weak (a : sourceClass P π v) (w : ParabolicTransfer P π σ)
    (d : P.Rallis) (h : ∀ hc, Strict P (LowerFamily.Z P hc))
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))))
    (hg : P.family.UpperBounds π B μ v) :
    Nonempty (P.family.Iterates π B μ) ∧
      ∀ T : P.family.Iterates π B μ, (∀ i, P.family.Doubled i (T i)) ∧
        ∃ b : Cases P.s P.xs → MarkedCycle, (∀ i, secondClass P T i (b i)) ∧
          (∑ i with ordinary P i, MYD.forget (b i) =
            ∑ i with ordinary P i, predicted P v i) ∧
          (P.s = .C ∨ P.s = .M → ∀ i, MYD.forget (b i) = predicted P v i) := by
  obtain ⟨hn,hT⟩ := double_integrals P r.strong hb hμ
  refine ⟨hn,fun T ↦ ⟨hT T,?_⟩⟩
  choose b hx _ using fun i ↦ projected_bound P r hb hμ hv T i hg
  exact ⟨b,hx,lemma_10_6 P r hb hμ hv a w d h hA T b hx (fun _ ↦ hg)⟩

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
