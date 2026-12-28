import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalProjection
import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalRestriction

/-! # The transpose kernel on the actual reciprocal characters -/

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
  {T : Set (P.R.G → ℂ)} (c : ∀ j, SmoothDual Z j T)
  (p : ∀ j, SiegelResidual.Projection P.factors Z B j (c j)
    (e (SiegelResidual.reverse j)))

theorem zero_iff (j : Lower P.xs) (x) : (p j).map x = 0 ↔ ∀ w,
    SiegelResidual.integral P.factors Z B (SiegelResidual.reverse j)
      (e (SiegelResidual.reverse j)) w x = 0 := by
  refine ⟨fun h w ↦ ?_,fun h ↦ ?_⟩
  · rw [← (p j).adjoint,h,map_zero]
  apply (c j).paired.right
  intro w
  rw [(p j).adjoint]
  exact h w

theorem kernel :
    (SiegelResidual.quotient P.factors Z B c e p).ker = ann P Z B e ∅ := by
  ext x
  constructor
  · intro hx j _ w
    change SiegelResidual.quotient P.factors Z B c e p x = 0 at hx
    exact (zero_iff P Z B e c p (SiegelResidual.reverse j) x).mp
      (congrFun hx (SiegelResidual.reverse j)) w
  intro hx
  change SiegelResidual.quotient P.factors Z B c e p x = 0
  funext j
  exact (zero_iff P Z B e c p j x).mpr (hx _ (Finset.notMem_empty _))

theorem singleton (j : Lower P.xs) (x) (hx : x ∈ ann P Z B e {SiegelResidual.reverse j}) :
    SiegelResidual.quotient P.factors Z B c e p x = Pi.single j ((p j).map x) := by
  funext i
  rw [quotient_apply]
  by_cases hi : i = j
  · subst i
    rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hi]
  exact (zero_iff P Z B e c p i x).mpr (hx _ (fun he ↦
    hi (congrArg SiegelResidual.reverse (Finset.mem_singleton.mp he))))

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
