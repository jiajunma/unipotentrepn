import CombUnipotent.Howe.CenterPoint
import CombUnipotent.Howe.PolarTwo

/-!
# The singleton criterion for quaternionic and two-row paintings

Quaternionic markings are positive, so the star algorithm gives
a single generator at every height. For the ordinary groups
apply the quasi-distinguished test at the appropriate first pair
of dual rows.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD DualPart _root_.ACResult _root_.Quaternionic

theorem star_generator {ys : DualPart} (p : Paint ys)
    (k : p.kind = .Cstar ∨ p.kind = .Dstar) : ∃ E, p.cycle = MYD.generator E := by
  cases p with
  | plain τ w h ht =>
    simp only [Paint.kind] at k
    cases e : τ.γ <;> simp [e,ordinary] at k
  | symp h t => exact ⟨_,(markedC_eq h t).trans (putMarks_basis _)⟩
  | orth h t => exact ⟨_,(markedD_eq h t).trans (putMarks_basis _)⟩

variable {x y : ℕ}

theorem two_quasi {γ : RootType} (h : OrbitInput [x,y] γ)
    (a : (ordinary γ = .C ∨ ordinary γ = .M) → x ≠ y) : Quasi [x,y] γ := by
  intro i e
  have hj : 0 < γ.pairStart i := by cases γ <;> simp [RootType.pairStart]
  by_cases h1 : γ.pairStart i = 1
  · have k : ordinary γ = .C ∨ ordinary γ = .M := by
      cases γ <;> simp_all [ordinary,RootType.pairStart]
    exact False.elim (a k (by simpa [h1,DualPart.row,h.regular] using e))
  rw [e,DualPart.row,h.regular,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp;omega)]
  rfl

theorem two_generator (p : Paint [x,y]) (a : (p.kind = .C ∨ p.kind = .M) → x ≠ y) :
    ∃ E, p.cycle = MYD.generator E := by
  cases p with
  | plain τ w h ht => exact quasi_generator h ht (two_quasi h a)
  | symp h t => exact star_generator _ (.inl rfl)
  | orth h t => exact star_generator _ (.inr rfl)

end BMSZ.Theory.Paper.Howe
