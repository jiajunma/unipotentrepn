import CombUnipotent.Analysis.NativeRallisSeries
import CombUnipotent.Analysis.NativeRallisSmaller

/-!
# Normalized induction and the smaller full lifts in type C*

The residual map is a quotient of both successive full lifts, on the given
lower diagrams. The topological assertion uses Schwartz generation only
on the closed invariant subspaces of the single induced representation.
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

variable (P : SiegelProblem)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
  {μ : ℝ} {π : P.A.G →* (E →L[ℂ] E)} {σ : P.A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  (r : SmoothPair P.A π σ B)
  (hb : Bounded P.A.native.geometry P.A.sig.kind.mult μ P.A.native.profile π B)
  (hμ : -(kappa P.s P.xs.sum (P.q.1+P.q.2) : ℝ) - 1 < μ)

/-- The last term is the Hausdorff cokernel of the actual upper arrow. -/
def ResidualQuotient (π : P.A.G →* (E →L[ℂ] E)) (B : Pairing E H) (μ : ℝ)
    (W : P.family.Residue (Lower P.xs)) (Y : Sections P.U) : Prop :=
  ∀ T : P.family.Iterates π B μ,
    ThirdQuotient (piAct (P.family.output T)) Y.τ (piAct (fun j ↦ ⇑(W.lifts π j)))

include r hb hμ

theorem theorem_7_12_d (hc : P.s = .Cstar)
    (W : P.family.Residue (Lower P.xs)) (d : Strict P W) :
    Nonempty (P.family.Iterates π B μ) ∧
    ∃ Y, OnParabolic P π σ Y ∧
      ((Y (SiegelFactors.first P.s)).Generated →
        ResidualQuotient P π B μ W (Y (SiegelFactors.first P.s))) := by
  obtain ⟨Y,hY,h⟩ := normalized_sections P r hb hμ
  let i := SiegelFactors.first P.s
  exact ⟨(double_integrals P r.strong hb hμ).1,Y,hY,fun gen T ↦
    induced_residual P r.strong hb hμ T hc W d (Y i) (h i) gen⟩

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
