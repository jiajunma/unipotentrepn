import CombUnipotent.Theory.SiegelPowersRowLower

/-! # Quaternionic parity separates reciprocal upper and lower vacuum weights -/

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

include hc in
/-- The exponent of a reciprocal upper character differs from the
lower vacuum exponent by an odd integer, including the zero lower orbit. -/
theorem odd (i : Cases P.s P.xs) :
    (-(((r.val.1 : ℤ) - r.val.2)/2) - (((i.val.1.1 : ℤ) - i.val.1.2)/2)) % 2 = 1 := by
  obtain ⟨hr,hp,hq⟩ := (lower_signatures (xs := P.xs) _).mp r.prop
  have hi : i.val.1 ∈ signatures .Cstar P.xs.sum := by
    have hv : i.val ∈ SectionTen.tests P.s P.xs.sum := i.prop
    simp only [hc,SectionTen.tests,oddFree,↓reduceIte,Finset.mem_product] at hv
    exact hv.1
  have hn := P.setup.size
  obtain ⟨hi,he⟩ := mem_signatures.mp hi
  have hv := (he (by decide)).1
  rw [show -(((r.val.1 : ℤ) - r.val.2)/2) - (((i.val.1.1 : ℤ) - i.val.1.2)/2)
      = (r.val.2 : ℤ) - i.val.1.1 + 1 by omega]
  omega

include hc hm
theorem cross (i : Cases P.s P.xs) :
    Excluded (Z.d r) (reciprocal (weight P.family i)) := by
  refine restricted P hc Z hm r (((i.val.1.1 : ℤ) - i.val.1.2)/2) _ ?_ ?_ ?_
  · intro a
    rw [reciprocal_apply,SiegelFrobenius.star P i hc,zpow_neg,inv_inv]
  · intro a
    rw [reciprocal_apply,norm_inv,weight_norm,inv_one]
  have := odd P hc r i
  omega

theorem different (j : Lower P.xs) (h : r ≠ j) : Excluded (Z.d r) (lower Z j) := by
  refine restricted P hc Z hm r (-(((j.val.1 : ℤ) - j.val.2)/2)) _
    (lower_sign Z j hm (SiegelRankOne.large hc P.factors.k P.family)) (lower_unit Z j) ?_
  intro e
  have hr := (lower_signatures (xs := P.xs) _ |>.mp r.prop).1
  have hj := (lower_signatures (xs := P.xs) _ |>.mp j.prop).1
  exact h (Subtype.ext (Prod.ext (by omega) (by omega)))

theorem smaller (hE : Exclusion) : SiegelTypes.Smaller P Z := by
  intro r v hn _
  constructor
  · intro j hj
    by_contra e
    exact hn (hE _ _ (different P hc Z hm r j e) v hj)
  intro i hi
  exact hn (hE _ _ (cross P hc Z hm r i) v hi)

end BMSZ.Theory.SiegelPowers.Signatures
