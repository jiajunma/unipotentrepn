import CombUnipotent.Theory.GoodIntegralFullDirect

/-! # The incoming image before passing to the closed quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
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

open SquareRoot FullBound

open ClassicalGroup StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {L : Sections R} {Y : Sections U}


/-- The map on the full double lifts contains every integrated vector
coming from the first term in Lemma 7.9(d). No injectivity is needed. -/
theorem incoming (hs : Setup s xs q)
    (p : CompletedTensor X L.X →L[ℂ] Y.X)
    (h : ∀ g x z, p (pureTensor (π g x) (L.τ (F.j g) z)) = p (pureTensor x z))
    (ht : ∀ k x z, p (pureTensor x (L.τ (F.ι k) z)) = Y.τ k (p (pureTensor x z)))
    (f : (∀ k, F.space k) →L[ℂ] L.X)
    (hf : ∀ g z, f (piAct F.action g z) = L.τ g (f z)) :
    ∃ P : total F π →L[ℂ] Y.X, (∀ g z, P (piAct (terminal F π) g z) = Y.τ g (P z)) ∧
      ∀ z, p (CompletedTensor.map (ContinuousLinearMap.id ℂ X) f z) ∈ Set.range P := by
  let i := fun k ↦ ContinuousLinearMap.single ℂ F.space k
  let r : ∀ k, (∀ j, F.space j) →L[ℂ] F.space k := fun k ↦ ContinuousLinearMap.proj k
  have hr (x) : ∑ k, i k (r k x) = x := Finset.univ_sum_single x
  have he (k g z) : (f.comp (i k)) (F.action k g z) = L.τ g ((f.comp (i k)) z) := by
    have eq : Pi.single k (F.action k g z) = piAct F.action g (Pi.single k z) := by
      funext a
      change Pi.single k (F.action k g z) a = F.action a g (Pi.single k z a)
      by_cases ha : a = k
      · subst a
        simp
      rw [Pi.single_eq_of_ne ha,Pi.single_eq_of_ne ha,map_zero]
    exact (congrArg f eq).trans (hf g _)
  choose Q hQ hk using fun k ↦ factor F p h ht hs k (f.comp (i k)) (he k)
  let P : total F π →L[ℂ] Y.X := ∑ k, (Q k).comp (ContinuousLinearMap.proj k)
  have ha (u : total F π) : P u = ∑ k, Q k (u k) := by simp [P]
  refine ⟨P,fun g z ↦ ?_,fun z ↦ ?_⟩
  · apply (ha (piAct (terminal F π) g z)).trans
    apply Eq.trans _ (congrArg (Y.τ g) (ha z)).symm
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ ↦ hk k g (z k))
  let e := ContinuousLinearMap.id ℂ X
  choose u hu using fun k ↦ hQ k (CompletedTensor.map e (r k) z)
  refine ⟨u,?_⟩
  rw [ha,Finset.sum_congr rfl (fun k _ ↦ hu k),← map_sum]
  have eq (k) : CompletedTensor.map e (f.comp (i k)) =
      (CompletedTensor.map e f).comp (CompletedTensor.map e (i k)) :=
    CompletedTensor.map_comp e f e (i k)
  apply congrArg p
  change ∑ k, CompletedTensor.map e (f.comp (i k)) (CompletedTensor.map e (r k) z) =
    CompletedTensor.map e f z
  simp only [eq,ContinuousLinearMap.comp_apply]
  rw [← map_sum]
  exact congrArg (CompletedTensor.map e f) (partition i r hr z)

end BMSZ.Theory.GoodIntegral.Residual
