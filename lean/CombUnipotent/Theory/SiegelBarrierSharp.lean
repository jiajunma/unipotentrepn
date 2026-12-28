import CombUnipotent.Theory.SiegelBarrierTotal

/-! # The exact length on each linear and genuine symplectic factor -/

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

theorem sum (h : P.s = .B ∨ P.s = .D) :
    ∃ i j : Characters P.s, i ≠ j ∧
      width P.s P.xs.sum (P.factors.ψ i) + width P.s P.xs.sum (P.factors.ψ j) =
        P.xs.sum+1 := by
  have ht := P.setup.parity
  rcases h with e|e
  · obtain ⟨i,j,hij⟩ := P.factors.two (.inl e)
    refine ⟨i,j,fun he ↦ hij (congrArg P.factors.ψ he),?_⟩
    simp only [e,↓reduceIte] at ht
    simp only [e,odd_sum _ _ ht]
  obtain ⟨i,j,hij,hi,_⟩ := SiegelCharacter.type_D P.factors e
  have hj : P.factors.ψ j ≠ 1 := fun eq ↦ hij (P.factors.distinct (hi.trans eq.symm))
  refine ⟨i,j,hij,?_⟩
  simp only [e,reduceCtorEq,↓reduceIte] at ht
  simp only [e,even_sum _ _ ht hi hj]

theorem attained (h : P.s = .B ∨ P.s = .D) (c : CW.ClosedRange) (b : Bounds P)
    (l : Characters P.s) :
    Chain (P.factors.series l).τ ⊥ ⊤ (width P.s P.xs.sum (P.factors.ψ l)) := by
  obtain ⟨i,j,hij,hs⟩ := sum P h
  obtain ⟨hi,hj⟩ := sharp_two P h c b i j hij hs
  rcases covers P h i j hij l with rfl|rfl
  · exact hi
  exact hj

theorem sharp (d : Transitions P) (c : CW.ClosedRange) (i : Characters P.s) :
    AtMost (P.factors.series i).τ (width P.s P.xs.sum (P.factors.ψ i)) ∧
    Chain (P.factors.series i).τ ⊥ ⊤ (width P.s P.xs.sum (P.factors.ψ i)) :=
  ⟨bounds P d i,attained P (axis P d) c (bounds P d) i⟩

theorem exact_length (d : Transitions P) (c : CW.ClosedRange) (i : Characters P.s)
    (r : ℕ) :
    AtMost (P.factors.series i).τ r ↔ width P.s P.xs.sum (P.factors.ψ i) ≤ r :=
  ⟨fun h ↦ h _ (sharp P d c i).2,fun h _ e ↦ ((sharp P d c i).1 _ e).trans h⟩

end BMSZ.Theory.SiegelBarrier
