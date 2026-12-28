import CombUnipotent.Theory.SiegelTypesLine

/-! # Multiplicity one across the full product of normalized factors -/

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
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors)
open SiegelSeed Diagonal.Forms
variable {ω : R.native.K →* ℂ} {x y : Space P}
  (hx : ∀ a : R.native.K, act P a.val x = ω a • x)
  (hy : ∀ a : R.native.K, act P a.val y = ω a • y)

include hx

theorem factor (j : Characters s) (a : R.native.K) :
    (P.series j).τ a.val (x j) = ω a • x j := congrFun (hx a) j

include hy

theorem same {i j : Characters s} (hi : x i ≠ 0) (hj : y j ≠ 0) : i = j := by
  apply restrict_injective P
  intro t ht
  exact (inducing (P.normalized i) (factor P hx i) hi t ht).trans
    (inducing (P.normalized j) (factor P hy j) hj t ht).symm

theorem multiple (hn : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let B := P.normalized i
  refine ⟨B.compact (y i) 1 / B.compact (x i) 1,?_⟩
  funext j
  by_cases h : i = j
  · subst j
    exact line B (factor P hx i) (factor P hy i) hi
  have hz : y j = 0 := Classical.byContradiction fun h' ↦ h (same P hx hy hi h')
  have hz' : x j = 0 := Classical.byContradiction fun h' ↦ h (same P hx hx hi h')
  rw [Pi.smul_apply,hz,hz',smul_zero]

end BMSZ.Theory.SiegelTypes
