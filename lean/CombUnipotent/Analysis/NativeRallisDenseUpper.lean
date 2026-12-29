import CombUnipotent.Analysis.NativeRallisOrdinary

/-!
# The direct Rallis map before any appeal to character independence

The map is an injection for every type. Outside the residual case the
length bound gives a dense range. The topology on that image is not used.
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

open OscillatorChoice.Rallis Family Family.SiegelFactors CW.Images
open Theory.SiegelFrobenius
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

namespace RallisRange
variable (P : SiegelProblem)

theorem dense_upper (hs : P.s ≠ .Cstar) :
    ∃ f : (∀ i, P.family.space i) →L[ℂ] (∀ j, (P.factors.series j).X),
      Function.Injective f ∧ DenseRange f ∧
        ∀ g x, f (piAct P.family.action g x) =
          piAct (fun j a ↦ (P.factors.series j).τ a) g (f x) := by
  let e := fun i ↦ Classical.choice (Theory.SiegelFrobenius.copy P.factors i (SiegelBoundary.upper P))
  refine ⟨Theory.SiegelFrobenius.joint P.factors e,Exact.joint_injective P e,?_,Theory.SiegelFrobenius.compatible P.factors e⟩
  intro y
  exact show y ∈ (Theory.SiegelFrobenius.joint P.factors e).range.topologicalClosure from
    (Exact.dense P hs e).symm ▸ Submodule.mem_top

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
