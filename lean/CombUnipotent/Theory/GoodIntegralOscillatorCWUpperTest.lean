import CombUnipotent.Theory.GoodIntegralOscillatorCWSharp

/-! # Vacuum tests separate the upper maps before any closed-image assertion -/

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

variable {i j : Cases P.s P.xs}

theorem test_zero (h : ¬ SiegelTypes.Contains P j i) (l : Characters P.s)
    (e : Copy P.factors j) (x : P.family.space j) : test P.factors i l (e.map x) = 0 := by
  obtain ⟨y,hy,hv⟩ := projected P.factors i e x
  have hz : y = 0 := by
    by_contra hn
    exact h (SiegelTypes.lift (P.family.d j) (P.family.χ j)
      (weight P.family i) (regular _ _) hn hy)
  let φ := (ContinuousMap.evalCLM ℂ (M := ℂ) 1).comp ((value P.factors l).comp e.map)
  have he := hv φ
  simp only [φ,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,
    e.equivariant,translate] at he
  rw [test_apply,← he,hz,map_zero,map_zero]
  rfl

variable (e : ∀ i, Copy P.factors i)

theorem intersect {x : P.family.space i} {y : P.family.space j}
    (hx : x ≠ 0) (he : (e i).map x = (e j).map y) :
    SiegelTypes.Contains P j i := by
  by_contra h
  apply hx
  apply detected P.factors i e x
  intro g
  rw [he,← (e j).equivariant]
  exact test_zero P h _ _ _

theorem disjoint {x : P.family.space i} {y : P.family.space j}
    (hij : i ≠ j) (he : (e i).map x = (e j).map y) : x = 0 := by
  by_contra hx
  have hy : y ≠ 0 := by
    intro h
    apply hx
    apply (e i).injective
    rw [he,h,map_zero,map_zero]
  exact hij (SiegelPowers.upper P i j (intersect P e hy he.symm) (intersect P e hx he))

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
