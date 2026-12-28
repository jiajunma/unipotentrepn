import CombUnipotent.Theory.GoodIntegralFullAssemble

/-! # Each factor of a direct Siegel decomposition is a quotient of the full lifts -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open ClassicalGroup StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {Y : Sections U}

variable {I : Type} {B : I → Sections R}
  (e : (∀ k, F.space k) ≃L[ℂ] (∀ j, (B j).X))
  (he : ∀ g z, e (piAct F.action g z) = piAct (fun j ↦ ⇑(B j).τ) g (e z))

include he in
theorem coordinate (j : I) : SplitImage F (B j) := by
  let p := (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap
  let l := e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun j ↦ (B j).X) j)
  let i := fun k ↦ p.comp (ContinuousLinearMap.single ℂ F.space k)
  let r := fun k ↦ (ContinuousLinearMap.proj k).comp l
  refine ⟨i,r,fun k g z ↦ ?_,fun x ↦ ?_⟩
  · have h : Pi.single k (F.action k g z) = piAct F.action g (Pi.single k z) := by
      funext a
      change Pi.single k (F.action k g z) a = F.action a g (Pi.single k z a)
      by_cases ha : a = k
      · subst a
        simp
      rw [Pi.single_eq_of_ne ha,Pi.single_eq_of_ne ha,map_zero]
    exact (congrArg p h).trans (congrFun (he g _) j)
  change ∑ k, p (Pi.single k (l x k)) = x
  rw [← map_sum,Finset.univ_sum_single]
  change e (e.symm (Pi.single j x)) j = x
  rw [ContinuousLinearEquiv.apply_symm_apply,Pi.single_eq_same]

include he in
theorem direct (hs : Setup s xs q) (j : I) (hy : Image F π (B j) Y) :
    ∃ P : total F π →L[ℂ] Y.X, Function.Surjective P ∧
      ∀ g z, P (piAct (terminal F π) g z) = Y.τ g (P z) :=
  assemble F hs (coordinate F e he j) hy

end BMSZ.Theory.GoodIntegral.FullBound
