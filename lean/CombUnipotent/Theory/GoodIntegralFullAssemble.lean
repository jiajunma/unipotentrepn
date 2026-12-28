import CombUnipotent.Theory.GoodIntegralFullFactors
import CombUnipotent.Theory.GoodIntegralFullPartition

/-! # Surjectivity from a split presentation by the Rallis summands -/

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
  {π : A.G →* (X →L[ℂ] X)} {L : Sections R} {Y : Sections U}

/-- Only the incoming embeddings have to be equivariant. A linear
splitting suffices for surjectivity on completed tensors. -/
def SplitImage (L : Sections R) : Prop :=
  ∃ (i : ∀ k, F.space k →L[ℂ] L.X) (r : ∀ k, L.X →L[ℂ] F.space k),
    (∀ k g z, i k (F.action k g z) = L.τ g (i k z)) ∧
      ∀ x, ∑ k, i k (r k x) = x

abbrev total (π : A.G →* (X →L[ℂ] X)) := ∀ k, summand F π k

theorem assemble (hs : Setup s xs q) (hi : SplitImage F L) (hy : Image F π L Y) :
    ∃ P : total F π →L[ℂ] Y.X, Function.Surjective P ∧
      ∀ g z, P (piAct (terminal F π) g z) = Y.τ g (P z) := by
  obtain ⟨i,r,he,hr⟩ := hi
  obtain ⟨p,hp,h,ht⟩ := hy
  choose Q hQ hk using fun k ↦ factor F p h ht hs k (i k) (he k)
  let P : total F π →L[ℂ] Y.X := ∑ k, (Q k).comp (ContinuousLinearMap.proj k)
  have ha (u : total F π) : P u = ∑ k, Q k (u k) := by simp [P]
  refine ⟨P,fun y ↦ ?_,fun g z ↦ ?_⟩
  · obtain ⟨z,rfl⟩ := hp y
    choose u hu using fun k ↦ hQ k (CompletedTensor.map (ContinuousLinearMap.id ℂ X) (r k) z)
    refine ⟨u,?_⟩
    rw [ha,Finset.sum_congr rfl (fun k _ ↦ hu k),← map_sum,partition i r hr]
  apply (ha (piAct (terminal F π) g z)).trans
  apply Eq.trans _ (congrArg (Y.τ g) (ha z)).symm
  rw [map_sum]
  exact Finset.sum_congr rfl (fun k _ ↦ hk k g (z k))

end BMSZ.Theory.GoodIntegral.FullBound
