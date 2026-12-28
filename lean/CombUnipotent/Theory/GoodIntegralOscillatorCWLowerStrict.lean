import CombUnipotent.Theory.GoodIntegralOscillatorCWLowerKernel

/-! # The exact lower contribution to the compact filtration -/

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
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Exact
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
variable (Z : P.family.Residue (Lower P.xs)) {L : Sections P.R} (B : Dual P.factors L)
  (e : ∀ r, SiegelResidual.Image P.factors Z B r)

variable (h : SiegelTypes.Smaller P Z)
include h

theorem ann_strict : StrictMono (ann P Z B e) := by
  intro J K hlt
  refine ⟨fun _ hx j hj ↦ hx j (fun hj' ↦ hj (hlt.1 hj')),?_⟩
  obtain ⟨i,hK,hJ⟩ := Finset.exists_of_ssubset hlt
  obtain ⟨x,t,hx,hn⟩ := lower_test P.factors Z B i (e i)
  have h₁ : x ∈ ann P Z B e K := by
    intro j hj w
    have hji : j ≠ i := fun he ↦ hj (he.symm ▸ hK)
    exact orthogonal P Z B j (e j) (SiegelResidual.lower Z i)
      (lower_cont Z i) (lower_zero P Z j h i hji) x t hx w
  intro h₂
  exact hn (h₂ h₁ i hJ _)

theorem lower_chain :
    Chain (SiegelResidual.factor P.factors).τ (ann P Z B e ∅) ⊤
      (Fintype.card (Lower P.xs)) := by
  have c := SiegelResidual.indexed (ann P Z B e) (ann_sub P Z B e) (ann_strict P Z B e h)
  rwa [ann_top] at c

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
