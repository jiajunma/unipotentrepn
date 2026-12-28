import CombUnipotent.Theory.SiegelBarrierLength
import CombUnipotent.Theory.SiegelLengthRallis

/-! # Lengths and the Rallis map on the two symplectic targets -/

noncomputable section

namespace BMSZ.Theory.SiegelBarrier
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

/-- The legal classes of Lee–Zhu (3.2). Either genuine quartic class
has the same width. The ordinary character determines its even class. -/
def Parameter (i : Characters P.s) (α : ℕ) : Prop :=
  (P.s = .B ∧ (α = 1 ∨ α = 3)) ∨
    (P.s = .D ∧ α = if P.factors.ψ i = 1 then 0 else 2)

def Transitions : Prop :=
  ∀ i, ∃ α, Parameter P i α ∧
    Nonempty (Spectrum (P.factors.series i) (P.xs.sum-1) ((P.xs.sum-1+α+1)/2))

theorem axis (d : Transitions P) : P.s = .B ∨ P.s = .D := by
  obtain ⟨_,h,_⟩ := d (SiegelFactors.first P.s)
  exact h.imp And.left And.left

theorem shift_parameter {i : Characters P.s} {α : ℕ} (h : Parameter P i α) :
    (P.xs.sum-1+α) % 2 = 1 ∧ (P.xs.sum-1+α+1)/2 = (P.xs.sum+α)/2 := by
  have hp := P.setup.parity
  have hk := P.setup.size
  rcases h with ⟨hb,ha|ha⟩|⟨hd,ha⟩
  · simp only [hb,↓reduceIte] at hp
    omega
  · simp only [hb,↓reduceIte] at hp
    omega
  simp only [hd,reduceCtorEq,↓reduceIte] at hp
  split at ha <;> omega

theorem width_eq {i : Characters P.s} {α : ℕ} (h : Parameter P i α) :
    width P.s P.xs.sum (P.factors.ψ i) =
    count (P.xs.sum-1) ((P.xs.sum-1+α+1)/2) := by
  have hp := P.setup.parity
  rcases h with ⟨hb,_⟩|⟨hd,rfl⟩
  · simp only [hb,↓reduceIte] at hp
    exact (congrArg (fun s ↦ width s P.xs.sum (P.factors.ψ i)) hb).trans
      (odd (P.factors.ψ i) hp α)
  simp only [hd,reduceCtorEq,↓reduceIte] at hp
  exact (congrArg (fun s ↦ width s P.xs.sum (P.factors.ψ i)) hd).trans
    (even (P.factors.ψ i) hp P.setup.size)

theorem bounds (d : Transitions P) : Bounds P := by
  intro i
  obtain ⟨α,h,⟨D⟩⟩ := d i
  rw [width_eq P h]
  exact D.length (P.factors.normalized i) (P.factors.natural i)

theorem rallis (d : Transitions P) (c : CW.ClosedRange) : P.Rallis :=
  rallis_of_bounds P (bounds P d) c (fun h ↦ by
    rcases axis P d with ht|ht <;> rw [h] at ht <;> contradiction)

end BMSZ.Theory.SiegelBarrier
