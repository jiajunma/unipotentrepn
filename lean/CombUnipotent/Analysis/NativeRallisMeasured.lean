import CombUnipotent.Analysis.NativeRallisParabolic

/-!
# Two successive integral lifts with their measured classes

Here the source on a good filtration has multiplicity-free marking.
The compact finite argument for the lower row avoids a generation
hypothesis for closed subspaces of the induced representation.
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
theorem marked_doubling (a : markedSource P π v) (w : ParabolicTransfer P π σ)
    (d : P.Rallis) (h : ∀ hc, Strict P (LowerFamily.Z P hc)) (hr : FixedReadings P.family)
    (hA : P.family.W.Filtered (P.U.native.paths (P.family.phase P.factors.k).target.finite)
      P.U.native.K.subtype (Cycle.orbitRanks P.U.space (doubledOrbit P.s P.xs (P.q.1+P.q.2)))) :
    (∃ a b, P.family.Measurements π B μ v a b ∧
        SectionTen.Equalities P.s P.xs P.q v a b) ∧
      P.family.Outputs π B μ v ∧
      Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) := by
  have hd := principal_witness P r hb hμ hv a w d h hA
  have g := cycle_bounds P hr a B μ
  have z := P.family.measure P.setup hv r.strong hb hμ g P.factors.k hd
  refine ⟨?_,z.outputs P.setup hv r.strong hb hμ g,double_integrals P r.strong hb hμ⟩
  obtain ⟨a,b,ha,hd⟩ := z
  exact ⟨a,b,ha,hd.equalities P.setup hv⟩

namespace Rows

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Rows s xs q A U R) [LocalAssumptions Z.support]

theorem doubling_outputs :
    let P := Z.normalizedProblem
    ∀ {E H : Type}
      [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
      [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
      [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
      [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
      {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)}
      {B : Pairing E H} {v : MarkedCycle},
      SmoothPair P.A π σ B →
      Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B →
      -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ →
      v ∈ fibreSpan P.s.dual (DualPart.momentDescent P.xs (P.q.1+P.q.2)) P.q →
      markedSource P π v → ParabolicTransfer P π σ →
      (∃ a b, P.family.Measurements π B μ v a b ∧
        SectionTen.Equalities P.s P.xs P.q v a b) ∧
      P.family.Outputs π B μ v ∧
      Nonempty (P.family.Iterates π B μ) ∧
      ∀ (T : P.family.Iterates π B μ) i, P.family.Doubled i (T i) := by
  intro P E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ π σ B v r hb hμ hv a w
  exact marked_doubling P r hb hμ hv a w Z.decomposition Z.strict
    (Z.diagrams Z.upper_mem).readings ((Z.diagrams Z.upper_mem).filtered xs)

end Rows
end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
