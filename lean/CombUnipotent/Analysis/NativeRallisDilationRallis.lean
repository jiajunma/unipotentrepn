import CombUnipotent.Analysis.NativeRallisDilationProduct

/-! # Scalar concentration implies the direct Rallis decomposition -/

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
open StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable (P : SiegelProblem)

theorem of_concentration (hs : P.s ≠ .Cstar)
    (h : ∀ j, Concentrates (P.factors.normalized j)) : P.Rallis := by
  let e := fun i ↦ Classical.choice (Theory.SiegelFrobenius.copy P.factors i (SiegelBoundary.upper P))
  let d := Theory.SiegelFrobenius.joint P.factors e
  have he := Theory.SiegelFrobenius.compatible P.factors e
  have a := (CW.upper_module P.family).frechet
  let : UniformSpace (∀ i, P.family.space i) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (∀ i, P.family.space i) := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := a
  have ho := onto_of_concentration P.factors.normalized
    (d := d) (CW.Images.strong (CW.upper_module P.family)) (upper_growth P)
    he (fun y hy ↦ (Exact.finite_onto P hs e y hy).exists) h
  exact .direct hs d ⟨Exact.joint_injective P e,ho⟩ he

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
