import CombUnipotent.Theory.SiegelPowersRowRank

/-! # Ratios of vacuum characters are integral powers of the compact determinant -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers.Signatures
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
  (hs : P.s = .B ∨ P.s = .D ∨ P.s = .Cstar) (i j : Cases P.s P.xs)

/-- The oriented factor for ordinary determinant powers. -/
theorem distance {x : ℂ} {u v : ℤ} {t : ℕ} (hx : x ≠ 0)
    (ht : u = t + v) : x ^ u = x ^ t * x ^ v := by
  rw [ht,zpow_add₀ hx,zpow_natCast]

/-- The oriented factor on the metaplectic cover. -/
theorem double_distance {z : ℂ} {u v : ℤ} {t : ℕ} (hz : z ≠ 0)
    (ht : u = 2*t + v) : z ^ u = (z ^ 2) ^ t * z ^ v := by
  rw [ht,zpow_add₀ hz,zpow_mul,zpow_natCast]
  norm_num

include hs
theorem ratio (hij : i.val.1.1 < j.val.1.1) (a : P.R.native.K) :
    weight P.family i a = SiegelRankOne.det P.R a ^ (j.val.1.1 - i.val.1.1) *
      weight P.family j a := by
  let v := (P.family.phase i).large.standard
  have hn := v.line.ne a.prop
  have hi := size P i
  have hj := size P j
  rcases hs with h|h|h
  · have hM := SiegelLift.metaplectic P.family i h
    rw [SiegelFrobenius.metaplectic P i h,SiegelFrobenius.metaplectic P j h,
      genuine hM (P.family.phase j).large.standard v a,SiegelRankOne.det,
      ← v.line.square hM _ a.prop]
    exact double_distance hn (by omega)
  · rw [SiegelFrobenius.symplectic P i h,SiegelFrobenius.symplectic P j h]
    rw [v.line.det (.inl (SiegelBoundary.real_kind (F := P.family) i h)) _ a.prop] at hn
    exact distance hn (by omega)
  rw [SiegelFrobenius.star P i h,SiegelFrobenius.star P j h]
  rw [v.line.det (.inr (SiegelRankOne.large h i P.family)) _ a.prop] at hn
  exact distance hn (by omega)

theorem ratio_other (hij : i.val.1.1 < j.val.1.1) (a : P.R.native.K) :
    weight P.family j a = (conj (SiegelRankOne.det P.R a)) ^ (j.val.1.1 - i.val.1.1) *
      weight P.family i a :=
  flip (weight_norm _ _ a) (weight_norm _ _ a) (ratio P hs i j hij a)

end BMSZ.Theory.SiegelPowers.Signatures
