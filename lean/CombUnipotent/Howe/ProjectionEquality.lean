import CombUnipotent.Howe.ProjectionRow

/-!
# Equality of the two top cycles and the zero-kernel test

The quotient cycle is always bounded above by the full cycle. In the
other direction only the detection statement of Lemma 10.8 on simple
layers of the kernel is needed. In particular the converse does not use
a cycle theory on unrelated orbits.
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

variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

variable {C : Associated.{0} (TargetGroup p).G} {v w : MarkedCycle}
  (hf : C.has (operators (row_rep P p)) v)
  (hi : C.has (operators (afterIntegral p D)) w)

include hf hi

theorem row_le : w ≤ v :=
  cycle_order (X := row_rep P p) (Y := afterIntegral p D) (q := project P p D)
    (project_equivariant P p D) (project_open P p D) (project_onto P p D) hf hi

theorem row_cycle_of_injective (hj : Function.Injective (project P p D)) : v = w := by
  obtain ⟨a,b,ha,hb,h⟩ := C.exact (r := operators (afterIntegral p D)) hf
    (project P p D) (project_open P p D) (project_onto P p D) (project_equivariant P p D)
  have : Subsingleton (project P p D).ker := by
    refine ⟨fun x y ↦ Subtype.ext (hj ?_)⟩
    exact (show project P p D x.val = 0 from x.prop).trans (show project P p D y.val = 0 from y.prop).symm
  exact h.trans (by rw [C.zero ha,zero_add,C.unique hb hi])

variable (hd : Visible (X := row_rep P p) C (rowKernel P p D))
include hd

theorem row_zero (le : v ≤ w) : (project P p D).ker = ⊥ :=
  kernel_detected (X := row_rep P p) (Y := afterIntegral p D) (q := project P p D)
    (row_smooth P p).chains.1 (project_equivariant P p D) (project_open P p D)
    (project_onto P p D) hf hi hd le

theorem row_cycle_iff : v = w ↔ Function.Injective (project P p D) :=
  ⟨fun h ↦ LinearMap.ker_eq_bot.mp (row_zero P p D hf hi hd h.le),
    row_cycle_of_injective P p D hf hi⟩

theorem row_radical_iff :
    v = w ↔ D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) :=
  (row_cycle_iff P p D hf hi hd).trans ((project_injective P p D).trans D.injective_iff)

theorem row_pure_iff :
    v = w ↔ ∀ z ∉ differences Q.ω (inputAction p (prior P p)),
      ∃ y t, D.matrix.form z (pureTensor y t) ≠ 0 :=
  (row_cycle_iff P p D hf hi hd).trans ((project_injective P p D).trans D.detects_iff)

theorem row_iso (le : v ≤ w) :
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ z, l.f (fullClass P p Q z) = D.matrix.form.ker.mkQ z := by
  have h := LinearMap.ker_eq_bot.mp (row_zero P p D hf hi hd le)
  have := (tail_smooth P p).poly
  exact ⟨rowIdentification P p D (tail_smooth P p) (tail_label P p)
    ((project_injective P p D).mp h),rfl,project_class P p D⟩

end BMSZ.Theory.Paper.Howe
