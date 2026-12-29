import CombUnipotent.Analysis.NativeRallisCokernel
import CombUnipotent.Analysis.NativeRallisApplication

/-! # Applying the strict Rallis sequence before computing any cycle -/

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

open OscillatorChoice.Rallis Family Family.SiegelFactors
open Moment.Cycle.Stabilizer.FamilyBounds
namespace RallisRange

variable (P : SiegelProblem)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π J)
  (hμ : -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ)

include hπ hb hμ

/-- The map from the smaller full lifts is onto the actual topological
cokernel, and is open. The upper lifts are the integral lifts. -/
theorem induced_residual (T : P.family.Iterates π J μ) (hc : P.s = .Cstar)
    (W : P.family.Residue (Lower P.xs)) (d : Strict P W) (Y : Sections P.U)
    (p : P.family.IntegralData π J (SiegelResidual.factor P.factors) Y)
    (gen : Y.Generated) :
    ThirdQuotient (piAct (P.family.output T)) Y.τ
      (piAct (fun j ↦ ⇑(W.lifts π j))) := by
  refine Exists.elim d fun f H ↦ ?_
  refine Exists.elim H fun p' V ↦ ?_
  exact P.family.star_sequence T P.setup hπ hb hμ hc P.factors.k
    W p gen (f := f) (p := p') V.1.injective V.2.1 V.2.2.1 V.2.2.2.1 V.2.2.2.2.1 V.2.2.2.2.2.1

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
