import CombUnipotent.Theory.GoodIntegralFullDescend
import CombUnipotent.Theory.GoodIntegralFullTwists
import CombUnipotent.Analysis.SymplecticSmallerFull

/-! # Exchange of coinvariants in one twisted summand -/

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

open StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n)
  {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
  (π : A.G →* (E →L[ℂ] E)) (χ : U.G →* ℂ) (t : U.G → Y →L[ℂ] Y)

abbrev joint := Full (StarExact.diagonal (Symplectic.target d.first).act
  (Symplectic.source d.second))

abbrev left := small (Symplectic.source d.first) (Symplectic.target d.first).act
  (Symplectic.source d.second) (reversed d.first)

abbrev right (y : U.G) := StarExact.second (Symplectic.target d.first).act
  (Symplectic.source d.second) ((Symplectic.target d.second).act y) (commutes d.second y)

abbrev space := iteratedFull π d.first d.second

theorem exchange (p : CompletedTensor E (joint d) →L[ℂ] Y)
    (h : ∀ g x z, p (pureTensor (π g x) (left d g z)) = p (pureTensor x z))
    (ht : ∀ k x z, χ k • p (pureTensor x (right d k z)) = t k (p (pureTensor x z))) :
    ∃ Q : space d π →L[ℂ] Y,
      (∀ z, ∃ w, Q w = p z) ∧
      ∀ k w, Q (weighted χ (twice d π) k w) = t k (Q w) := by
  let hc := reversed d.first
  let a := Symplectic.source d.first
  let b := (Symplectic.target d.first).act
  let c := Symplectic.source d.second
  let v := (Symplectic.target d.second).act
  have hv := commutes d.second
  obtain ⟨L,he,hl⟩ := descend π (left d) p (right d)
    (fun k ↦ small_commutes a b c hc (v k) (hv k)) χ t h ht
  obtain ⟨f,hf⟩ := full_exchange π a b c hc
  refine ⟨L.comp f.symm.toContinuousLinearMap,fun z ↦ ?_,fun k w ↦ ?_⟩
  · refine ⟨f (StarExact.proj _ z),?_⟩
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply,he]
  obtain ⟨x,rfl⟩ := f.surjective w
  have et := full_exchange_equivariant π a b c hc (v k) (hv k) f hf x
  change L (f.symm (χ k • StarExact.second (StarExact.first π a b hc) c (v k)
    (hv k) (f x))) = t k (L (f.symm (f x)))
  rw [← et,← map_smul,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact hl k x

end BMSZ.Theory.GoodIntegral.FullBound
