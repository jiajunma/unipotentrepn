import CombUnipotent.Analysis.NativeRallisDenseGrowth
import CombUnipotent.Analysis.NativeRallisDenseComparison

/-!
# Lemma 7.9 on the compact finite subspaces in the direct cases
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
open StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable (P : SiegelProblem)

theorem lemma_7_9_finite (hs : P.s ≠ .Cstar) (e : ∀ i, Copy P.factors i) :
    ∃ u : finiteSpace P.R.native.K.subtype (CW.upperAction P.family) ≃ₗ[ℂ]
        finiteSpace P.R.native.K.subtype (CW.seriesAction P.factors),
      ∀ x, (u x).val = Theory.SiegelFrobenius.joint P.factors e x.val := by
  obtain ⟨u,hu⟩ := Globalization.finite_equiv (t := CW.upperAction P.family)
    (r := CW.seriesAction P.factors) (i := P.R.native.K.subtype)
    (Exact.joint_injective P e) (Theory.SiegelFrobenius.compatible P.factors e)
    (fun y hy ↦ (Exact.finite_onto P hs e y hy).exists)
  refine ⟨u,fun x ↦ ?_⟩
  simpa only [u.symm_apply_apply] using (hu (u x)).symm

theorem of_scalar_generation (hs : P.s ≠ .Cstar)
    (h : ∀ j, (P.factors.series j).WholeGenerated) : P.Rallis := by
  let e := fun i ↦ Classical.choice (Theory.SiegelFrobenius.copy P.factors i (SiegelBoundary.upper P))
  let d := Theory.SiegelFrobenius.joint P.factors e
  have he := Theory.SiegelFrobenius.compatible P.factors e
  have a := (CW.upper_module P.family).frechet
  let : UniformSpace (∀ i, P.family.space i) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (∀ i, P.family.space i) := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := a
  have ha : Accepts P.R.dg id (piAct P.family.action)
      (Rapid P.R.dg (RadialGrowth.weight P.R.native.coord)) :=
    accepts_rapid (CW.Images.strong (CW.upper_module P.family)) (upper_growth P)
  have ho := Sections.onto_of_generation (Y := P.factors.series) (d := d)
    he ha (fun y hy ↦ (Exact.finite_onto P hs e y hy).exists) h
  exact .direct hs d ⟨Exact.joint_injective P e,ho⟩ he

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
