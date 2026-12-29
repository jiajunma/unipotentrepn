import CombUnipotent.Analysis.NativeRallisFiltered

/-! # The weak sum in type C* for arbitrary source multiplicities -/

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

def sourceClass (π : P.A.G →* (E →L[ℂ] E)) (v : MarkedCycle) :=
  (assignment (P.family.phase P.factors.k).source
      (DualPart.momentDescent P.xs (P.q.1+P.q.2))).has π v

set_option maxHeartbeats 1400000 in
include r hb hμ hv in
theorem sum_residual (a : sourceRanks P π v) {v₀ : MarkedCycle}
    (a₀ : sourceClass P π v₀) (w : ParabolicTransfer P π σ)
    (hc : P.s = .Cstar) (h : Strict P (LowerFamily.Z P hc))
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2))))
    (T : P.family.Iterates π B μ) (b : Cases P.s P.xs → SYD.Cycle)
    (hx : ∀ i, P.family.W.has (P.family.output T i) (b i)) :
    ∑ i, b i = ∑ i, predicted P v i := by
  obtain ⟨Y,ht,z⟩ := normalized_sections P r hb hμ
  let j := SiegelFactors.first P.s
  have hy := induced_ranks P hv a w ht j
  let W := LowerFamily.Z P hc
  obtain ⟨f,u,hi,hf,hs,ho,hk,he,_⟩ := h
  obtain ⟨_,_,_,_,hc',hq⟩ := P.family.star_closure T P.setup r.strong hb hμ hc P.factors.k
    W (z j) (f := f) (p := u) hi.injective hf hs ho hk he hA (P.family.W.sum hx) hy
  have hl := FamilyBounds.Lower.first W P.setup hc P.factors.k a₀
    (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)
  have hi' : Continuous fun k ↦ (P.U.native.K.subtype k)⁻¹ := continuous_subtypeVal.inv
  rw [predicted_sum P hv, show doubleFactor P.s = 1 by rw [hc]; rfl,one_smul]
  exact WeakAC.exact (dk := P.U.dk) P.setup hc hA.visible
    (fun j ↦ FamilyBounds.Lower.smaller W π hc (P.family.phase P.factors.k).target j (hl j))
    (fun j ↦ Two.smaller_strong π (W.d j).first (W.d j).second hi')
    (fun j ↦ Two.smaller_accepts π (W.d j).first (W.d j).second hi')
    (fun j ↦ Two.smaller_dual π (W.d j).first (W.d j).second)
    hc' hy hq

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
