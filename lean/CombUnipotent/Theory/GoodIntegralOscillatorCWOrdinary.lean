import CombUnipotent.Theory.GoodIntegralOscillatorCWSpan

/-! # Classical character independence suffices for the actual common tests -/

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

abbrev Distribution (R : ClassicalGroup) :=
  Theory.Action R.G → testFunctions R.G →ₗ[ℂ] ℂ

variable (χ : Distribution R)

def classical : ClassicalTests R.G := ⟨{A | Object R A},χ⟩

def model (A : Theory.Action R.G) : CharacterModel :=
  @CharacterModel.mk
    (WavefrontRow.Incidence.Germs.NuclearModel.mk R.G R.dg (classical χ).space A)
    (inferInstanceAs (TopologicalSpace R.G))

theorem model_valid : (model χ A).Valid ↔
    Regular R.dg (classical χ).space A ∧ FiniteRule R.dg (classical χ).space A := Iff.rfl

variable (h : ∀ A, Object R A → (model χ A).Valid)
include h

theorem restrict_trace (a : Object R A) :
    (characters R).trace A = (χ A).comp (restrict R) :=
  restriction (J := classical χ) a ((model_valid χ).mp (h A a)).2

theorem independent (m : LiftMultiplicity R) (hi : (classical χ).space.Independent) :
    (characters R).Independent := by
  intro I π hπ hs hn
  rw [linearIndependent_iff']
  intro s z hz
  apply (linearIndependent_iff'.mp (hi I π hπ hs hn)) s z
  apply detect_zero m
  · apply sum_order
    intro i
    apply scale_order
    exact ((model_valid χ).mp (h _ (hπ i))).1.bound
  let P : (testFunctions R.G →ₗ[ℂ] ℂ) →ₗ[ℂ] (tests R →ₗ[ℂ] ℂ) :=
    ⟨⟨fun t ↦ t.comp (restrict R),fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  change P (∑ i ∈ s, z i • χ (π i)) = 0
  rw [map_sum]
  simp only [map_smul]
  have he (i) : P (χ (π i)) = ((characters R).trace ∘ π) i :=
    (restrict_trace χ h (hπ i)).symm
  simp only [he]
  exact hz

theorem additive (ha : (classical χ).space.Additive) : (characters R).Additive := by
  constructor
  · intro V hv hs
    have e : χ V = 0 := ha.1 V hv hs
    rw [restrict_trace χ h hv,e,LinearMap.zero_comp]
    rfl
  intro U hu V hv W hw e
  have t : χ V = χ U + χ W := ha.2 U hu V hv W hw e
  rw [restrict_trace χ h hu,restrict_trace χ h hv,restrict_trace χ h hw,t]
  rfl

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
