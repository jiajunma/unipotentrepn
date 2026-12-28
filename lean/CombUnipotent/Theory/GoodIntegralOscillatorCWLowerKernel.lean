import CombUnipotent.Theory.GoodIntegralOscillatorCWLowerAverage

/-! # Annihilators of lower sections from the invariant integral -/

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

def ann (J : Finset (Lower P.xs)) : Submodule ℂ (SiegelResidual.factor P.factors).X where
  carrier := {x | ∀ j ∉ J, ∀ w, SiegelResidual.integral P.factors Z B j (e j) w x = 0}
  add_mem' := by
    intro x y hx hy j hj w
    rw [map_add,hx j hj w,hy j hj w,zero_add]
  smul_mem' := by
    intro c x hx j hj w
    rw [map_smul,hx j hj w,smul_zero]
  zero_mem' := fun _ _ _ ↦ map_zero _

theorem ann_iff (J : Finset (Lower P.xs)) (x) : x ∈ ann P Z B e J ↔
    ∀ j ∉ J, ∀ w, SiegelResidual.integral P.factors Z B j (e j) w x = 0 := Iff.rfl

private theorem product_slice {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y → ℂ} (h : Continuous (fun z : X × Y ↦ f z.1 z.2)) (x : X) :
    Continuous (f x) := h.comp (continuous_const.prodMk continuous_id)

theorem integral_fixed (j : Lower P.xs) (w : Z.space j) :
    Continuous (SiegelResidual.integral P.factors Z B j (e j) w) :=
  product_slice (f := fun y x ↦ SiegelResidual.integral P.factors Z B j (e j) y x)
    (integral_continuous P.factors Z B j (e j)) w

set_option maxHeartbeats 540000 in
theorem ann_sub (J : Finset (Lower P.xs)) :
    Subrepresentation (SiegelResidual.factor P.factors).τ (ann P Z B e J) := by
  constructor
  · change IsClosed {x | ∀ j ∉ J, ∀ w, SiegelResidual.integral P.factors Z B j (e j) w x = 0}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun w ↦ ?_
    exact isClosed_eq (integral_fixed P Z B e j w) continuous_const
  intro g x hx j hj w
  rw [integral_adjoint]
  exact hx j hj _

theorem ann_top : ann P Z B e Finset.univ = ⊤ := by
  exact top_unique fun _ _ j hj ↦ (hj (Finset.mem_univ j)).elim

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
