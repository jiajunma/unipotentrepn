import CombUnipotent.Analysis.OpenCellRallisSequence
import CombUnipotent.Analysis.OpenCellRallisEquiv

/-! # Openness and compact transport on the direct-sum side of Lemma 7.9 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Symplectic.Two
attribute [local instance] StarExact.full_smul model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace SiegelFactors
variable (P : F.SiegelFactors) {L : Characters s → Sections R}

theorem open_sum (e : (∀ k, F.space k) →L[ℂ] (∀ j, (P.series j).X))
    (h : Function.Surjective e) : IsOpenMap e := by
  let : ∀ r, UniformSpace (F.space r) := fun _ ↦ IsTopologicalAddGroup.rightUniformSpace _
  have : ∀ r, IsUniformAddGroup (F.space r) := fun _ ↦ isUniformAddGroup_of_addCommGroup
  have : ∀ r, CompleteSpace (F.space r) := fun r ↦
    QuotientAddGroup.completeSpace_right _ (relations (Symplectic.source (F.d r).ambient)).toAddSubgroup
  have : BaireSpace (∀ i, (P.series i).X) := frechet_baire _
  exact open_of_surjective e h

theorem direct (M : ∀ i, ScalarSection P.chart (P.ψ i) (L i))
    (e : (∀ k, F.space k) →L[ℂ] (∀ j, (P.series j).X)) (h : Function.Bijective e)
    (he : ∀ g z, e (piAct F.action g z) = piAct (fun j a ↦ (P.series j).τ a) g (e z)) :
    ∃ a : (∀ k, F.space k) ≃L[ℂ] (∀ j, (L j).X), ∀ g z,
      a (piAct F.action g z) = piAct (fun j b ↦ (L j).τ b) g (a z) := by
  let e₀ := LinearEquiv.ofBijective e.toLinearMap h
  have hi : Continuous e₀.symm := by
    apply ((P.open_sum e h.2).isQuotientMap e.continuous h.2).continuous_iff.mpr
    exact continuous_id.congr fun z ↦ (e₀.symm_apply_apply z).symm
  let b : (∀ k, F.space k) ≃L[ℂ] (∀ j, (P.series j).X) :=
    { e₀ with continuous_toFun := e.continuous, continuous_invFun := hi }
  choose f hf ha using fun i ↦ (P.normalized i).identify (M i)
  refine ⟨b.trans (ContinuousLinearEquiv.piCongrRight f), fun g z ↦ ?_⟩
  funext i
  change f i (e (piAct F.action g z) i) = (L i).τ g (f i (e z i))
  rw [he]
  exact ha i g _

end SiegelFactors

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
