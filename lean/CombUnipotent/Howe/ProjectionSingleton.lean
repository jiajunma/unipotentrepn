import CombUnipotent.Howe.ProjectionMinimal
import CombUnipotent.MYD.Singleton

/-!
# Recovering an individual signed diagram of multiplicity one

The order is on the marked cycles before forgetting any sign.
The quasi-distinguished criterion gives the singleton directly
from the extended painting, including both choices of marking.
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

open Orbit.MYD DualPart _root_.ACResult

theorem singleton_squeeze {E : ILS} {v : MarkedCycle}
    (hv : 0 ≤ v) (b : v ≤ MYD.generator E) (nz : v ≠ 0) :
    v = MYD.generator E := by
  obtain ⟨y,hy⟩ := Finsupp.support_nonempty_iff.mpr nz
  have hr := (support_positive hv hy).trans_le (b y)
  have eq : E.marked = y := by
    by_contra ne
    simp [MYD.generator,ne] at hr
  subst y
  apply le_antisymm b
  intro x
  by_cases e : E.marked = x
  · subst x
    have hp := support_positive hv hy
    simp only [MYD.generator,Finsupp.single_eq_same]
    omega
  simpa [MYD.generator,Finsupp.single_apply,e] using hv x

theorem quasi_generator {ys : DualPart} {τ : PBP} {w : PPSet}
    (h : OrbitInput ys τ.γ) (ht : (τ,w) ∈ extended ys τ.γ) (q : Quasi ys τ.γ) :
    ∃ E, (Paint.plain τ w h ht).cycle = MYD.generator E := by
  obtain ⟨E,e,_⟩ := q.singleton h ht
  exact ⟨E,by simp [Paint.cycle,e,_root_.ACResult.realize,MYD.generator]⟩

variable {x : ℕ}

theorem first_quasi (γ : RootType) (h : OrbitInput [x] γ) : Quasi [x] γ := by
  intro i he
  have hp : 0 < γ.pairStart i := by cases γ <;> simp [RootType.pairStart]
  rw [he,DualPart.row,h.regular,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega)]
  rfl

theorem metaplectic_generator (p : Paint [x]) (k : p.kind = .M) :
    ∃ E, p.cycle = MYD.generator E := by
  cases p with
  | plain τ w h ht => exact quasi_generator h ht (first_quasi _ h)
  | symp | orth => cases k

end BMSZ.Theory.Paper.Howe
