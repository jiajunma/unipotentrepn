import CombUnipotent.Theory.SiegelTypesAverage

/-! # One-sided exclusion suffices for each pair of signatures -/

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

open SiegelSeed
open Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

def Contains (i j : Cases P.s P.xs) : Prop :=
  ∃ v : Model (P.family.n i), v ≠ 0 ∧
    (∀ u : (P.family.S i).native.K, Symplectic.source (P.family.d i).ambient u.val v = v) ∧
    (∀ a : P.R.native.K, SiegelFrobenius.twisted (P.family.d i) (P.family.χ i) a.val v =
      SiegelFrobenius.weight P.family j a • v)

def Mutual : Prop :=
  ∀ i j, Contains P i j → Contains P j i → i = j

theorem of_upper (h : Upper P) : Mutual P := by
  rintro i j ⟨v,hn,hv,he⟩ _
  exact h i j v hn hv he

end BMSZ.Theory.SiegelTypes
