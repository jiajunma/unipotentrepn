import CombUnipotent.Analysis.NativeRallisInduced
import CombUnipotent.Analysis.NativeRallisTwists

/-!
# Applying the direct sum at a fixed Siegel problem

There is no choice of cycle, orbit data or parabolic comparison in the
construction of the integral outputs.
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

theorem ambient_tests : AmbientTests P.family :=
  fun i g ↦ DFunLike.congr_fun (P.twist i) g.val

include hπ hb hμ

theorem double_integrals :
    Nonempty (P.family.Iterates π J μ) ∧
      ∀ (T : P.family.Iterates π J μ) i, P.family.Doubled i (T i) :=
  ⟨P.family.iterates_exist P.setup hπ hb hμ,fun T i ↦
    P.family.signed_integral T i P.setup hπ hb hμ (ambient_tests P)⟩

/-- Both characters for B and D, both determinant indices for C and M,
and the single balanced row for D*. -/
theorem induced_direct (d : P.Rallis) (T : P.family.Iterates π J μ)
    (hn : P.s ≠ .Cstar) (Y : Characters P.s → Sections P.U)
    (p : ∀ j, P.family.IntegralData π J (P.factors.series j) (Y j)) :
    P.family.InducedSum T Y := by
  obtain ⟨e,he⟩ := direct P d hn
  exact P.family.star_sum T P.setup hπ hb hμ p e he

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
