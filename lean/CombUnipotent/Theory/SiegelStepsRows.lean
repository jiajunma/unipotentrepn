import CombUnipotent.Theory.SiegelStepsAxis

/-! # Length and Rallis comparison in the three compact group rows -/

noncomputable section

namespace BMSZ.Theory.SiegelSteps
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
variable (P : SiegelProblem)
open GoodIntegral.OscillatorChoice.Rallis
open SiegelLength

variable (j : Characters P.s)

def Transitions : Prop :=
  let L := P.factors.series (SiegelFactors.first P.s)
  ((P.s = .C ∨ P.s = .M) ∧ Nonempty (Local L (determinant P.R) (P.xs.sum/2) false)) ∨
    (P.s = .Dstar ∧ Nonempty (Local L 1 (P.xs.sum/2) true))

theorem cases_of (d : Transitions P) : P.s = .C ∨ P.s = .M ∨ P.s = .Dstar := by
  rcases d with ⟨hc|hm,_⟩|⟨hd,_⟩
  · exact .inl hc
  · exact .inr (.inl hm)
  exact .inr (.inr hd)

theorem single (d : Transitions P) : ¬ (P.s = .B ∨ P.s = .D) ∧ P.s ≠ .Cstar := by
  rcases cases_of P d with e|e|e <;> rw [e] <;> decide

theorem bounds (d : Transitions P) : Bounds P := by
  intro i
  let j := SiegelFactors.first P.s
  have e : i = j := by
    have h := (single P d).1
    have p := i.isLt
    have q := j.isLt
    simp only [ite_eq_right h] at p q
    exact Fin.ext (by omega)
  rw [e]
  let B := P.factors.normalized j
  have hn := P.factors.natural j
  rcases d with ⟨h,⟨D⟩⟩|⟨h,⟨D⟩⟩
  · have hl := D.length B hn (determinant_square P.R)
    intro a c
    have hb := (hl a c).trans (Finset.card_insert_le _ _)
    rw [Finset.card_singleton] at hb
    rcases h with ht|ht <;> simpa only [ht,SiegelLength.width] using hb
  have hl := D.length B hn (by simp)
  simpa only [h,SiegelLength.width,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    Finset.card_singleton] using hl

theorem rallis (d : Transitions P) (c : CW.ClosedRange) : P.Rallis :=
  rallis_of_bounds P (bounds P d) c (fun h ↦ ((single P d).2 h).elim)

theorem exact_length (d : Transitions P) (c : CW.ClosedRange) (r : ℕ) :
    AtMost (P.factors.series j).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ j) ≤ r := by
  refine ⟨fun h ↦ ?_,fun h _ hc ↦ (bounds P d j _ hc).trans h⟩
  obtain ⟨hu,hs⟩ := single P d
  have hb := SiegelLength.one P.factors j hu h _
    (SiegelBarrier.total_chain P hs c (bounds P d))
  rcases cases_of P d with e|e|e <;> simpa only [e,SiegelLength.width,SiegelCriterion.length] using hb

end BMSZ.Theory.SiegelSteps
