import CombUnipotent.Theory.SiegelPowersRowDistance

/-! # One of the two upper occurrences is forbidden -/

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

include hs
/-- When the smaller positive signature saturates the target rank,
the larger signature has fewer negative rows. -/
theorem one_side (hij : i.val.1.1 < j.val.1.1) :
    Excluded (P.family.d i) (weight P.family j) ∨
      Excluded (P.family.d j) (weight P.family i) := by
  have hp := rank P hs
  have hn := P.setup.size
  have hj := size P j
  have hk := Nat.sub_pos_of_lt hij
  by_cases h : i.val.1.1 < P.R.space.gradingSignature.1
  · left
    refine ⟨true,_,grading P hs,?_,hk,fun a ↦ ?_⟩
    · rw [source_signature P i]
      exact h
    rw [value P hs i]
    exact ratio P hs i j hij a
  right
  refine ⟨false,_,grading P hs,?_,hk,fun a ↦ ?_⟩
  · rw [source_signature P j]
    change j.val.1.2 < P.R.space.gradingSignature.1
    split at hp <;> omega
  rw [value P hs j]
  exact ratio_other P hs i j hij a

variable (hE : Exclusion)
include hE
theorem forbidden (h : Excluded (P.family.d i) (weight P.family j)) :
    ¬ SiegelTypes.Contains P i j := by
  rintro ⟨v,hn,_,hv⟩
  exact hn (hE _ _ h v (test P hs i j hv))

theorem ordered (hij : i.val.1.1 < j.val.1.1) :
    ¬ SiegelTypes.Contains P i j ∨ ¬ SiegelTypes.Contains P j i :=
  (one_side P hs i j hij).imp (forbidden P hs i j hE) (forbidden P hs j i hE)

theorem mutual_upper : SiegelTypes.Mutual P := by
  intro i j hi hj
  rcases lt_trichotomy i.val.1.1 j.val.1.1 with he|he|he
  · exact False.elim ((ordered P hs i j hE he).elim (· hi) (· hj))
  · have a := size P i
    have b := size P j
    exact Subtype.ext (Prod.ext (Prod.ext he (by omega))
      ((ordinary P hs i).trans (ordinary P hs j).symm))
  exact False.elim ((ordered P hs j i hE he).elim (· hj) (· hi))

end BMSZ.Theory.SiegelPowers.Signatures
