import CombUnipotent.Theory.SiegelPowersRowMutual

/-! # Both grades of a smaller quaternionic source have insufficient rank -/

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
open SiegelResidual
variable (P : SiegelProblem) (hc : P.s = .Cstar)
  (Z : P.family.Residue (Lower P.xs)) (hm : SignsMatch Z) (r : Lower P.xs)

include hc
theorem compact_rank : P.R.space.gradingSignature.1 = P.xs.sum := by
  rw [rank P (.inr (.inr hc)),ite_eq_left hc]

theorem det_ne (a : P.R.native.K) : SiegelRankOne.det P.R a ≠ 0 := by
  let v := (P.family.phase P.factors.k).large.standard
  have hn := v.line.ne a.prop
  rw [v.line.det (.inr (SiegelRankOne.large hc P.factors.k P.family)) _ a.prop] at hn
  exact hn

include hm
theorem deficient (b : Bool) :
    (if b then (Z.H r).space.gradingSignature.1 else (Z.H r).space.gradingSignature.2) <
      P.R.space.gradingSignature.1 := by
  have he := (lower_signatures (xs := P.xs) _ |>.mp r.prop).1
  have hn := P.setup.size
  rw [compact_rank P hc,(Z.H r).native.matched.signature,hm r]
  split <;> omega

theorem restricted (u : ℤ) (η : P.R.native.K → ℂ)
    (hu : ∀ a, η a = SiegelRankOne.det P.R a ^ u) (hn : ∀ a, ‖η a‖ = 1)
    (he : -(((r.val.1 : ℤ) - r.val.2)/2) ≠ u) : Excluded (Z.d r) η := by
  let t := -(((r.val.1 : ℤ) - r.val.2)/2)
  have h (a : P.R.native.K) : lower Z r a = SiegelRankOne.det P.R a ^ t :=
    lower_sign Z r hm (SiegelRankOne.large hc P.factors.k P.family) a
  have hd := grading P (.inr (.inr hc))
  rcases he.lt_or_gt with e|e
  · refine ⟨false,(u-t).toNat,hd,deficient P hc Z hm r false,by unfold t; omega,fun a ↦ ?_⟩
    change lower Z r a = (conj (SiegelRankOne.det P.R a)) ^ (u-t).toNat * η a
    refine flip (hn _) (lower_unit _ _ _) ?_
    rw [hu,h]
    exact distance (det_ne P hc a) (by unfold t; omega)
  refine ⟨true,(t-u).toNat,hd,deficient P hc Z hm r true,by unfold t; omega,fun a ↦ ?_⟩
  change lower Z r a = SiegelRankOne.det P.R a ^ (t-u).toNat * η a
  rw [hu,h]
  exact distance (det_ne P hc a) (by unfold t; omega)

end BMSZ.Theory.SiegelPowers.Signatures
