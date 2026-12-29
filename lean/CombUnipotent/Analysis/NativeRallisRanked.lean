import CombUnipotent.Analysis.NativeRallisParabolic

/-!
# The weak sum with arbitrary ranks in the direct sum cases

The source is read by ranks on a good filtration. The output classes
are those of the actual weighted second integral quotients.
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

def sourceRanks (π : P.A.G →* (E →L[ℂ] E)) (v : MarkedCycle) : Prop :=
  ranked (P.family.phase P.factors.k).source
    (DualPart.momentDescent P.xs (P.q.1+P.q.2)) (⇑π) (MYD.forget v)

abbrev predicted (v : MarkedCycle) (i : Cases P.s P.xs) :=
  SectionTen.target P.s P.xs P.q v i.val

include hv in
theorem predicted_sum :
    ∑ i, predicted P v i = doubleFactor P.s • InducedWeak P.s P.xs P.q v := by
  change ∑ i ∈ (tests P.s P.xs.sum).attach, SectionTen.target P.s P.xs P.q v i.val = _
  rw [Finset.sum_attach,sum_target,
    prop_10_5_formula P.setup.good P.setup.part P.setup.size P.setup.row P.setup.star_even hv]
  rfl

include hv in
omit [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem induced_ranks (a : sourceRanks P π v) (w : ParabolicTransfer P π σ)
    {Y : Characters P.s → Sections P.U} (h : OnParabolic P π σ Y) (j : Characters P.s) :
    P.family.W.has (Y j).τ (InducedWeak P.s P.xs P.q v) :=
  from_ranks P.factors.chart P.setup hv (Classical.choice (w j _ (h j))) a

include r hb hμ hv in
theorem sum_direct (a : sourceRanks P π v) (w : ParabolicTransfer P π σ)
    (d : P.Rallis) (hn : P.s ≠ .Cstar) (T : P.family.Iterates π B μ)
    (b : Cases P.s P.xs → SYD.Cycle) (hx : ∀ i, P.family.W.has (P.family.output T i) (b i)) :
    ∑ i, b i = ∑ i, predicted P v i := by
  obtain ⟨Y,ht,h⟩ := normalized_sections P r hb hμ
  have he := induced_direct P r.strong hb hμ d T hn Y h
  rw [predicted_sum P hv,← characters_card P.s]
  exact P.family.W.sum_equiv hx (induced_ranks P hv a w ht) he

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
