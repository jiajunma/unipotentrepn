import CombUnipotent.Theory.SiegelDeterminantRows

/-! # Eliminating all compact type separation hypotheses in (7.9)(b) -/

noncomputable section

namespace BMSZ.Theory.SiegelDeterminant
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
open Orbit SiegelBoundary SiegelFrobenius
variable (hs : P.s = .C ∨ P.s = .M) (i : Cases P.s P.xs)

theorem sign_value (a : P.R.native.K) (ha : Fock.full (rep P.R a.val) = -1) :
    (P.family.χ i).val a.val = if i.val.2 then -1 else 1 := by
  rw [P.twist]
  split
  · exact ha
  rfl

include hs

theorem upper : SiegelTypes.Upper P := by
  intro i j v hn _ ht
  apply Subtype.ext
  apply Prod.ext
  · exact (balanced_pair P hs i).trans (balanced_pair P hs j).symm
  by_contra hij
  obtain ⟨he,hd⟩ := signs P hs i
  refine hn (absent (P.family.d i) he hd (dimension P hs i) (vacuum_fixed P hs i) v ?_)
  intro a ha
  have hb : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar := hs.imp_right Or.inl
  have h := ht a
  change (P.family.χ i).val a.val • ((P.family.d i).ambient.atPoint (a.val,1)).op v =
    weight P.family j a • v at h
  rw [sign_value P i a ha,SiegelFrobenius.balanced P j hb a,
    show Moment.determinant P.R.native.defining.data.rep a.val = -1 from ha] at h
  cases h₁ : i.val.2 <;> cases h₂ : j.val.2 <;> simp [h₁,h₂] at h hij
  · exact h
  exact neg_eq_iff_eq_neg.mp h

theorem separate (hc : Closed P.factors) : Separate P.factors :=
  SiegelTypes.separate P hc (SiegelTypes.of_upper _ (upper P hs))

theorem models (hc : ClosedSum P.factors) (hl : SiegelResidual.AtMost (act P.factors) 2) :
    SiegelCriterion.Models P := by
  have h : P.s ≠ .Cstar := by rcases hs with h|h <;> simp [h]
  refine SiegelTypes.by_length P h hc (SiegelTypes.of_upper _ (upper P hs)) ?_
  rcases hs with h|h <;> simpa only [SiegelCriterion.length,h] using hl

end BMSZ.Theory.SiegelDeterminant
