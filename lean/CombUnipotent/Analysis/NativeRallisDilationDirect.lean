import CombUnipotent.Analysis.NativeRallisDilationConcentrates
import CombUnipotent.Analysis.NativeRallisDilationRows
import CombUnipotent.Analysis.NativeRallisApplication

/-! # The full Fréchet direct sums of Lemma 7.9(a) through (c) -/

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
open StarExact.Decay RootDensity
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable (P : SiegelProblem)

theorem scalar_concentration (j : Characters P.s) :
    Concentrates (P.factors.normalized j) := by
  obtain ⟨_,hv⟩ := P.supported
  exact DilationCoordinates.concentrates P.setup hv (P.factors.natural j) _

/-- Every choice of nonzero Frobenius copies gives an isomorphism. -/
theorem joint_equiv (hs : P.s ≠ .Cstar) (e : ∀ i, Copy P.factors i) :
    ∃ a : (∀ i, P.family.space i) ≃L[ℂ] (∀ j, (P.factors.series j).X),
      (∀ x, a x = Theory.SiegelFrobenius.joint P.factors e x) ∧
      ∀ g x, a (piAct P.family.action g x) =
        piAct (fun j k ↦ (P.factors.series j).τ k) g (a x) := by
  let d := Theory.SiegelFrobenius.joint P.factors e
  have he := Theory.SiegelFrobenius.compatible P.factors e
  have a := (CW.upper_module P.family).frechet
  let : UniformSpace (∀ i, P.family.space i) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (∀ i, P.family.space i) := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := a
  have ho := onto_of_concentration P.factors.normalized
    (d := d) (CW.Images.strong (CW.upper_module P.family)) (upper_growth P)
    he (fun y hy ↦ (Exact.finite_onto P hs e y hy).exists) (scalar_concentration P)
  obtain ⟨w,hw⟩ := topological (CW.upper_module P.family).frechet
    (CW.series_module P.factors).frechet d ⟨Exact.joint_injective P e,ho⟩
  unfold d at hw
  rw [← hw] at he
  exact ⟨w,fun x ↦ DFunLike.congr_fun hw x,he⟩

theorem lemma_7_9_direct (hs : P.s ≠ .Cstar) : P.Rallis :=
  of_concentration P hs (scalar_concentration P)

theorem lemma_7_9_direct_all {s : Kind} {k : ℕ} {R : ClassicalGroup} (hs : s ≠ .Cstar)
    (a : Allowed s k) (r : R.CoverData) (e : Large s k R.sig) :
    ∃ (xs : DualPart) (q : Signs) (A U : ClassicalGroup) (Z : Rows s xs q A U R),
      xs.sum = k ∧ Z.normalizedProblem.Rallis ∧
      ∃ w : (∀ i, Z.normalizedProblem.family.space i) ≃L[ℂ] (∀ j, (Z.factors.series j).X),
        ∀ g x, w (piAct Z.normalizedProblem.family.action g x) =
          piAct (fun j k ↦ (Z.factors.series j).τ k) g (w x) := by
  obtain ⟨xs,q,A,U,hk,⟨Z⟩⟩ := rows_exist a r e
  have h := lemma_7_9_direct Z.normalizedProblem hs
  exact ⟨xs,q,A,U,Z,hk,h,direct _ h hs⟩

end RallisRange
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
