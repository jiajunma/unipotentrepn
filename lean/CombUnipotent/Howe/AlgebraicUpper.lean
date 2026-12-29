import CombUnipotent.Howe.RecordedTiny

/-!
# The marked upper estimate for the full algebraic history

The history may use independent polynomial models on successive rows.
The conclusion concerns all compatible good filtrations of its own
algebraic module, including when the module vanishes.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.RootDensity Analysis.Positive.ClassicalRoots
open Theory.GoodTower Construction RowCharacters Orbit Orbit.MYD _root_.ILS
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open BMSZ.AC

variable {xs : DualPart} {p : Paint xs} {A : AlgebraicRow (groupAt p.kind p.sign)}

theorem algebraic_recorded (h : AlgebraicHistory p A) :
    ∃ v, A.M.Recorded (atCover p) (SquareRoot.orbit p) v ∧ v ≤ p.cycle := by
  induction xs with
  | nil => exact ⟨_,recorded_seed h,le_rfl⟩
  | cons x xs ih =>
    by_cases hd : 2 ≤ (TargetGroup p).sig.dim
    · obtain ⟨B,hB,Q,hQ⟩ := h
      obtain ⟨u,hu,hb⟩ := ih hB
      exact recorded_step p hd hQ (retype_recorded p.dual hu) hb
    exact ⟨_,recorded_tiny p (by omega) h,le_rfl⟩

theorem algebraic_upper (h : AlgebraicHistory p A) :
    ∃ v ≤ p.cycle, MultiplicityFree v ∧
      ∀ U : HC.Filtration A.M, U.Marks (SquareRoot.orbit p) v := by
  obtain ⟨v,hv,hle⟩ := algebraic_recorded h
  exact ⟨v,hle,hv.choose_spec.1,hv.marks⟩

end BMSZ.Theory.Paper.Howe
