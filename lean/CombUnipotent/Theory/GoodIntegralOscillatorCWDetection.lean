import CombUnipotent.Theory.GoodIntegralOscillatorCWIndependent

/-! # Independence on a finite collection of ordinary irreducible characters -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

variable {I : Type} (π : I → Theory.Action R.G)
  (a : ∀ i, Object R (π i)) (s : ∀ i, (π i).Simple)
  (e : ∀ i j, ∀ u : (π i).V ≃L[ℂ] (π j).V,
    (π i).Intertwines (π j) u.toContinuousLinearMap → i = j)
  (m : LiftMultiplicity R) (X : ClassicalTests R.G)
  (h : ∀ i, π i ∈ X.cw ∧ (model X.trace (π i)).Valid)

include a s e m h

theorem independent_on (hi : X.space.Independent) :
    LinearIndependent ℂ ((characters R).trace ∘ π) := by
  have hc (i) : (characters R).trace (π i) = (X.trace (π i)).comp (restrict R) :=
    restriction (J := X) (a i) ((model_valid _).mp (h i).2).2
  rw [linearIndependent_iff']
  intro S z hz
  apply (linearIndependent_iff'.mp (hi I π (fun i ↦ (h i).1) s e)) S z
  apply detect_zero m
  · apply sum_order
    intro i
    apply scale_order
    exact ((model_valid _).mp (h i).2).1.bound
  let P : (testFunctions R.G →ₗ[ℂ] ℂ) →ₗ[ℂ] (tests R →ₗ[ℂ] ℂ) :=
    ⟨⟨fun t ↦ t.comp (restrict R),fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  change P (∑ i ∈ S, z i • X.trace (π i)) = 0
  rw [map_sum]
  have he (i) : P (X.trace (π i)) = ((characters R).trace ∘ π) i := (hc i).symm
  simp only [map_smul,he]
  exact hz

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
