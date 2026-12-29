import CombUnipotent.Analysis.NativeRallisRealCharts

/-! # A marked representative of any measured weak rank on the genuine source -/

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


include r in
omit [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H] in
theorem source_of_ranks (a : sourceRanks P π v) :
    ∃ w, sourceClass P π w ∧ MYD.forget w = MYD.forget v := by
  let d := (P.family.phase P.factors.k).source
  let xs := DualPart.momentDescent P.xs (P.q.1+P.q.2)
  obtain ⟨ρ,w,hρ,hw,e⟩ := (Weak.actual_iff_ranked d xs r.genuine
    (Weak.adjoint d r.strong) r.strong).mpr a
  have h : ρ = π := MonoidHom.ext fun g ↦ congrFun hρ g
  subst ρ
  exact ⟨w,hw,e⟩

include r hb hμ hv in
theorem total_of_ranks (a : sourceRanks P π v) (w : ParabolicTransfer P π σ)
    (h : ∀ hc, Strict P (LowerFamily.Z P hc))
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2)))) :
    TotalReading P π B μ v := by
  by_cases hc : P.s = .Cstar
  · obtain ⟨_,a₀,_⟩ := source_of_ranks P r a
    intro T b hT
    exact sum_residual P r hb hμ hv a a₀ w hc (h hc) hA T _
      (fun i ↦ forget_output P T i (b i) (hT i))
  exact total_direct P r hb hμ hv a w hc hA

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
