import CombUnipotent.Theory.SiegelLengthNumbers
import CombUnipotent.Theory.SiegelCriterionLength

/-! # Summing the individual bounds on the actual principal series -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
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

def Coordinate : Prop :=
  P.s = .B ∨ P.s = .D → ∀ i, Images (act P.factors) (project P.factors i)

def Bounds : Prop :=
  ∀ i, AtMost (P.factors.series i).τ (width P.s P.xs.sum (P.factors.ψ i))

theorem ordinary (hs : P.s = .B ∨ P.s = .D) (h : Coordinate P) (b : Bounds P) :
    AtMost (act P.factors) (P.xs.sum + 1) := by
  have ht := P.setup.parity
  have hc := h hs
  rcases hs with e|e
  · obtain ⟨i,j,hij⟩ := P.factors.two (.inl e)
    have ha := two P.factors i j (.inl e) (fun eq ↦ hij (congrArg P.factors.ψ eq))
      (hc i) (b i) (b j)
    simp only [e,↓reduceIte] at ht
    simpa only [e,odd_sum _ _ ht] using ha
  obtain ⟨i,j,hij,hi,_⟩ := SiegelCharacter.type_D P.factors e
  have hj : P.factors.ψ j ≠ 1 := fun eq ↦ hij (P.factors.distinct (hi.trans eq.symm))
  have ha := two P.factors i j (.inr e) hij (hc i) (b i) (b j)
  simp only [e,reduceCtorEq,↓reduceIte] at ht
  simpa only [e,even_sum _ _ ht hi hj] using ha

theorem product (h : Coordinate P) (b : Bounds P) :
    AtMost (act P.factors) (SiegelCriterion.length P.s P.xs.sum) := by
  by_cases hs : P.s = .B ∨ P.s = .D
  · have a := ordinary P hs h b
    rcases hs with e|e <;> simpa only [e,SiegelCriterion.length] using a
  have a := one P.factors (first P.s) hs (b _)
  have e : width P.s P.xs.sum (P.factors.ψ (first P.s)) =
      SiegelCriterion.length P.s P.xs.sum := by
    generalize P.factors.ψ (first P.s) = ψ
    -- Reduce only the external integer calculation.
    have hu (s : Kind) (h : ¬(s = .B ∨ s = .D)) :
        width s P.xs.sum ψ = SiegelCriterion.length s P.xs.sum := by
      cases s <;> simp_all only [width,SiegelCriterion.length,or_true,true_or,not_true_eq_false]
    exact hu _ hs
  rwa [e] at a

theorem star (hc : P.s = .Cstar) (b : Bounds P) :
    AtMost (SiegelResidual.factor P.factors).τ (P.xs.sum+1) := by
  simpa only [hc,width,SiegelResidual.factor] using b (first P.s)

end BMSZ.Theory.SiegelLength
