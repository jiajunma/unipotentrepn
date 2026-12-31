import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedOrdinary

/-! # Finite families of admissible simple representations suffice -/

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

theorem independent (χ : Distribution R)
    (h : ∀ A, Admitted R A → A.Simple → (model (classical χ) A).Valid)
    (hi : (classical χ).space.Independent) : (characters R).Independent := by
  intro I π a s e
  exact independent_on π a s e (classical χ) (fun i ↦ ⟨a i,h _ (a i) (s i)⟩) hi

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hRegularTrace : Fact (LocalData.RegularTraceOn D)]

/-- Only the finitely many simple modules occurring in a putative
linear relation must be covered by a common ordinary test space. -/
def finiteFamilies (D : LocalData) (R : ClassicalGroup) : Prop :=
  ∀ S : Set (Theory.Action R.G), S.Finite → (∀ A ∈ S, Admitted R A ∧ A.Simple) →
    ∃ X : ClassicalTests R.G, X.space ∈ D.characters R.G ∧
      ∀ A ∈ S, A ∈ X.cw ∧ model X A ∈ D.regularModels

theorem independent_of_families (h : finiteFamilies D R) :
    (characters R).Independent := by
  intro I π a s e
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro S
  let ψ : S → Theory.Action R.G := π ∘ Subtype.val
  obtain ⟨X,hX,q⟩ := h (Set.range ψ) (Set.finite_range ψ)
    (by rintro _ ⟨i,rfl⟩; exact ⟨a i,s i⟩)
  apply independent_on ψ (fun i ↦ a i) (fun i ↦ s i)
    (fun i j u he ↦ Subtype.ext (e i j u he)) X
  · exact fun i ↦ ⟨(q _ (Set.mem_range_self i)).1,
      hRegularTrace.out _ (q _ (Set.mem_range_self i)).2⟩
  exact hCharacterIndependent.out _ hX

theorem from_ordinary (X : ClassicalTests R.G) (h : X.space ∈ D.characters R.G)
    (g : ∀ A, Admitted R A → A.Simple → A ∈ X.cw ∧ model X A ∈ D.regularModels) :
    (characters R).Independent :=
  independent_of_families (D := D) fun _ _ a ↦
    ⟨X,h,fun A ha ↦ g A (a _ ha).1 (a _ ha).2⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
