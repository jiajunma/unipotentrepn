import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedDistribution

/-! # Passing independence to left compact-finite tests using finite order -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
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
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

section
variable {I : Type} (π : I → Theory.Action R.G)
  (a : ∀ i, Admitted R (π i)) (s : ∀ i, (π i).Simple)
  (e : ∀ i j, ∀ u : (π i).V ≃L[ℂ] (π j).V,
    (π i).Intertwines (π j) u.toContinuousLinearMap → i = j)
  (X : ClassicalTests R.G)
  (h : ∀ i, π i ∈ X.cw ∧ TraceDistribution (R := R) X (π i))

include a s e h

theorem TraceDistribution.independent_on (hi : X.space.Independent) :
    LinearIndependent ℂ ((characters R).trace ∘ π) := by
  rw [linearIndependent_iff']
  intro S z hz
  apply (linearIndependent_iff'.mp (hi I π (fun i ↦ (h i).1) s e)) S z
  apply FiniteOrder.detect
  · exact FiniteOrder.sum S fun i ↦ (h i).2.bounded.scale (z i)
  let P : (testFunctions R.G →ₗ[ℂ] ℂ) →ₗ[ℂ] (tests R →ₗ[ℂ] ℂ) :=
    ⟨⟨fun t ↦ t.comp (restrict R),fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  change P (∑ i ∈ S, z i • X.trace (π i)) = 0
  rw [map_sum]
  have he (i) : P (X.trace (π i)) = ((characters R).trace ∘ π) i :=
    (h i).2.restrict_eq (a i)
  simp only [map_smul,he]
  exact hz

end

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hRegularTrace : Fact (LocalData.RegularTraceOn D)]

/-- Only the finitely many simple modules occurring in a putative
linear relation must be covered by a common ordinary test space. -/
def distributionFamilies (D : LocalData) (R : ClassicalGroup) : Prop :=
  ∀ S : Set (Theory.Action R.G), S.Finite → (∀ A ∈ S, Admitted R A ∧ A.Simple) →
    ∃ X : ClassicalTests R.G, X.space ∈ D.characters R.G ∧
      ∀ A ∈ S, A ∈ X.cw ∧ TraceDistribution (R := R) X A

omit hRegularTrace in
theorem independent_of_distributions (h : distributionFamilies D R) :
    (characters R).Independent := by
  intro I π a s e
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro S
  let ψ : S → Theory.Action R.G := π ∘ Subtype.val
  obtain ⟨X,hX,q⟩ := h (Set.range ψ) (Set.finite_range ψ)
    (by rintro _ ⟨i,rfl⟩; exact ⟨a i,s i⟩)
  apply TraceDistribution.independent_on ψ (fun i ↦ a i) (fun i ↦ s i)
    (fun i j u he ↦ Subtype.ext (e i j u he)) X
  · exact fun i ↦ q _ (Set.mem_range_self i)
  exact hCharacterIndependent.out _ hX

omit hRegularTrace in
theorem from_distributions (X : ClassicalTests R.G) (h : X.space ∈ D.characters R.G)
    (g : ∀ A, Admitted R A → A.Simple → A ∈ X.cw ∧ TraceDistribution (R := R) X A) :
    (characters R).Independent :=
  independent_of_distributions (D := D) fun _ _ a ↦
    ⟨X,h,fun A ha ↦ g A (a _ ha).1 (a _ ha).2⟩

omit hCharacterIndependent in
theorem distributionFamilies_of_regular (h : finiteFamilies D R) :
    distributionFamilies D R := by
  intro S hS hs
  obtain ⟨X,hX,q⟩ := h S hS hs
  exact ⟨X,hX,fun A ha ↦ ⟨(q A ha).1,.of_valid (hs A ha).1
    (hRegularTrace.out _ (q A ha).2)⟩⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
