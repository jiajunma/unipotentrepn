import CombUnipotent.Theory.GoodIntegralOscillatorCWLowerStrict

/-! # Vanishing on the upper image using the opposite compact characters -/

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

theorem ann_row (i : Cases P.s P.xs) (u : Copy P.factors i) (x : P.family.space i) :
    firstMap P.factors (u.map x) ∈ ann P Z B e ∅ := by
  let f := (firstMap P.factors).comp u.map
  let M := (ann P Z B e ∅).comap f.toLinearMap
  have hs : Subrepresentation (P.family.action i) M := by
    apply SiegelLength.preimage _ (ann_sub P Z B e ∅)
    intro g y
    change firstMap P.factors (u.map (P.family.action i g y)) = _
    rw [u.equivariant]
    rfl
  have hv : SiegelRankOne.vector P.family i ∈ M := by
    intro j _ w
    exact orthogonal P Z B j (e j) (reciprocal (weight P.family i))
      ((regular P.family i).comp continuous_inv) (opposite_zero P Z j h i)
      (firstMap P.factors (u.map (SiegelRankOne.vector P.family i))) _
      (upper_section P.factors i u) w
  change x ∈ M
  rcases SiegelFrobenius.simple P.family i M hs.1 hs.2 with hm|hm
  · rw [hm,Submodule.mem_bot] at hv
    exact (u.nonzero (by rw [hv,map_zero])).elim
  rw [hm]
  exact Submodule.mem_top

theorem ann_upper (u : ∀ i, Copy P.factors i) :
    (SiegelResidual.upper P.factors u).range.topologicalClosure ≤ ann P Z B e ∅ := by
  refine Submodule.topologicalClosure_minimal _ ?_ (ann_sub P Z B e ∅).1
  rintro _ ⟨x,rfl⟩
  change firstMap P.factors (SiegelFrobenius.joint P.factors u x) ∈ ann P Z B e ∅
  rw [SiegelFrobenius.joint_apply,map_sum]
  exact Submodule.sum_mem _ fun j _ ↦ ann_row P Z B e h j (u j) _

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
