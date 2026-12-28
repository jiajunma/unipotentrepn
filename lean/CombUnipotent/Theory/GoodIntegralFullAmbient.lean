import CombUnipotent.Theory.GoodIntegralFullExchange

/-! # From ambient Rallis coinvariants to the two full lifts -/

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

variable {j : A.G →* R.G} {ι : U.G →* R.G}

abbrev ambient := Full (Symplectic.source d.ambient)

theorem on_ambient (hs : ∃ X, Splits X d.ambient d.first d.second j ι)
    (p : CompletedTensor E (ambient d) →L[ℂ] Y)
    (h : ∀ g x z, p (pureTensor (π g x) (trivialAction d.ambient (j g) z)) =
      p (pureTensor x z))
    (ht : ∀ k x z, χ k • p (pureTensor x (trivialAction d.ambient (ι k) z)) =
      t k (p (pureTensor x z))) :
    ∃ Q : space d π →L[ℂ] Y,
      (∀ z, ∃ w, Q w = p z) ∧
      ∀ k w, Q (weighted χ (twice d π) k w) = t k (Q w) := by
  obtain ⟨X,hX⟩ := hs
  obtain ⟨e,he,he'⟩ := full_presentation hX
  let f := CompletedTensor.congr (ContinuousLinearEquiv.refl ℂ E) e.symm
  let r := p.comp f.toContinuousLinearMap
  have er (x z) : r (pureTensor x (e z)) = p (pureTensor x z) := by
    simp only [r,f,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      CompletedTensor.congr_pure,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have l (g x z) : r (pureTensor (π g x) (left d g z)) = r (pureTensor x z) := by
    obtain ⟨u,rfl⟩ := e.surjective z
    rw [show left d g (e u) = _ from (he g u).symm,er,er,h]
  have b (k x z) : χ k • r (pureTensor x (right d k z)) = t k (r (pureTensor x z)) := by
    obtain ⟨u,rfl⟩ := e.surjective z
    rw [show right d k (e u) = _ from (he' k u).symm,er,er,ht]
  obtain ⟨Q,hQ,hk⟩ := exchange d π χ t r l b
  refine ⟨Q,fun z ↦ ?_,hk⟩
  obtain ⟨z,rfl⟩ := f.surjective z
  exact hQ z

end BMSZ.Theory.GoodIntegral.FullBound
