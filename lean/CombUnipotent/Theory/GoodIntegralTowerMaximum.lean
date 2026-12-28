import CombUnipotent.Theory.GoodIntegralTowerIndependent

/-! # The real rank cancels the entire dependence on the outer variable -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite

theorem simplex (R : Signature) :
    R.kind.delta * (R.rank : ℝ) ≤ (R.dim : ℝ) := by
  rw [Kind.delta,← R.copies_eq]
  exact_mod_cast R.weight_bound

theorem sum_min {n m : ℕ} (t : Coord n) (r : Coord m) :
    mixed t r ≤ (m : ℝ) * mass t := by
  rw [mixed,mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    _ ≤ ∑ _j : Fin m, |t i| := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = _ := by simp

variable (S A : Stage)

theorem kernel_max (h : S.G) (g : A.G) : kernel S A h g ≤ kernel S A 1 g := by
  let t := S.native.coord h
  let r := A.native.coord g
  let s := A.sig.kind
  have hm : s.beta * mixed t r ≤ s.alpha * A.sig.dim * mass t := by
    apply (mul_le_mul_of_nonneg_left (sum_min t r) (Kind.beta_pos s).le).trans
    rw [s.beta_eq,← mul_assoc,mul_assoc s.alpha]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (simplex A.sig) s.alpha_pos.le) (mass_nonneg t)
  have h0 : S.native.coord 1 = 0 := S.native.defining.data.identity
  unfold kernel Analysis.joint
  rw [h0,Real.exp_le_exp]
  have z : mixed (0 : Coord S.sig.rank) r = 0 := by simp [mixed,abs_nonneg]
  rw [z,show mass (0 : Coord S.sig.rank) = 0 by simp [mass]]
  dsimp only [s,t,r] at hm
  linarith

end BMSZ.Theory.GoodIntegral.TowerBounds
