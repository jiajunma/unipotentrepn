import CombUnipotent.Analysis.NativeRallisCycles

/-!
# The induced cycles on the normalized sections

The transfer is the source and target comparison with real wavefront
cycles together with induction on the flag. Its two sides refer to
the representations in the actual parabolic charts.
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

def ParabolicTransfer (π : P.A.G →* (E →L[ℂ] E)) (σ : P.A.G →* (H →L[ℂ] H)) : Prop :=
  ∀ (j : Characters P.s) (Y : Sections P.U),
    InducedCharts π σ P.factors.chart (P.factors.ψ j) Y →
      Nonempty (RealTransfer P.factors.chart (⇑π) (⇑Y.τ))

include r hb hμ hv in
theorem measured_sections (a : markedSource P π v) (w : ParabolicTransfer P π σ) :
    ∃ Y, OnParabolic P π σ Y ∧
      ∀ j, P.family.SectionInduction π B v (P.factors.series j) (Y j) := by
  obtain ⟨Y,ht,h⟩ := normalized_sections P r hb hμ
  refine ⟨Y,ht,fun j ↦ ?_⟩
  obtain ⟨b,c,hI⟩ := h j
  exact ⟨b,c,hI,induced_cycle P r hv a (Classical.choice (w j (Y j) (ht j)))⟩

include r hb hμ hv in
theorem principal_witness (a : markedSource P π v) (w : ParabolicTransfer P π σ)
    (d : P.Rallis) (h : ∀ hc, Strict P (LowerFamily.Z P hc))
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2)))) :
    P.family.PrincipalData π B v := by
  obtain ⟨Y,t,p⟩ := measured_sections P r hb hμ hv a w
  by_cases hc : P.s = .Cstar
  · let W := LowerFamily.Z P hc
    obtain ⟨f,u,hi,hf,hs,ho,hk,he,_⟩ := h hc
    have hl := FamilyBounds.Lower.first W P.setup hc P.factors.k (source_assignment P r a)
      (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)
    exact P.family.principal_filtered W hc (p (SiegelFactors.first P.s))
      hi.injective hf hs ho hk he hA
      (fun j ↦ FamilyBounds.Lower.smaller W π hc (P.family.phase P.factors.k).target j (hl j))
  obtain ⟨e,he⟩ := direct P d hc
  exact P.family.principal_direct (characters_card P.s) p e he

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
