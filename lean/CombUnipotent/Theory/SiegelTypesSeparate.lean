import CombUnipotent.Theory.SiegelTypesShare

/-! # Submodule separation by one-sided exclusion in the Schwartz models -/

noncomputable section

namespace BMSZ.Theory.SiegelTypes
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
  {M : Submodule ℂ (Space P.factors)} {i j : Cases P.s P.xs}

theorem contains (hM : Stable P.factors M) (hm : Minimal P.factors M)
    (hC : Closed P.factors) (hi : Occurs P.factors M i) (hj : Occurs P.factors M j) :
    Contains P i j := by
  obtain ⟨e⟩ := copy P.factors i (SiegelBoundary.upper P)
  obtain ⟨x,hx,hx',he⟩ := hj
  obtain ⟨z,hz⟩ := contained P.factors hM hm hi hC e hx
  change e.map z = x at hz
  have hn : z ≠ 0 := fun h ↦ hx' (hz.symm.trans (by rw [h,map_zero]))
  have ht (a : P.R.native.K) : P.family.action i a.val z = weight P.family j a • z := by
    apply e.injective
    rw [e.equivariant,map_smul,hz,he]
  exact lift (P.family.d i) (P.family.χ i) (weight P.family j) (regular _ _) hn ht

theorem separate (hC : Closed P.factors) (h : Mutual P) : Separate P.factors := by
  intro N hN hm i j hi hj
  exact h i j (contains P hN hm hC hi hj) (contains P hN hm hC hj hi)

end BMSZ.Theory.SiegelTypes
