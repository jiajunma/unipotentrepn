import CombUnipotent.Howe.FullRows
import CombUnipotent.Analysis.InductionGrowth

/-!
# The growth step on each actual extended painting

The two consecutive deletions use the shifts of the three actual
groups. The last step has no fictitious second predecessor.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open Analysis (GrowthStep)
open Analysis.ActualMargins (Rows)

def order : {xs : DualPart} → Paint xs → ℝ
  | [],_ => 0
  | _ :: _,p => rowOrder p

variable {x y : ℕ} {xs : DualPart}

theorem order_cons (p : Paint (x :: xs)) : order p = rowOrder p := rfl

theorem successive (p : Paint (x :: y :: xs)) :
    Rows (TargetGroup p).sig (SourceGroup p).sig (SourceGroup p.tail).sig x y xs := by
  have h : (x :: y :: xs).Pairwise (· ≥ ·) := (GoodParameter.parameter p).orbit.sorted.pairwise
  refine ⟨?_,?_,(GoodParameter.parameter p.tail).orbit.head_pos,
    (List.pairwise_cons.mp h).1 y (by simp),?_,?_,?_⟩
  · rw [source_kind,target_kind]
  · rw [source_kind,target_kind,p.dual]
    cases p.kind <;> rfl
  · rw [target_kind]
    exact painted_dimension p
  · rw [source_kind]
    exact source_dimension p
  · rw [source_kind]
    exact source_dimension p.tail

theorem next_order (p : Paint (x :: y :: xs)) :
    order p.tail = ((SourceGroup p.tail).sig.dim : ℝ) -
      (SourceGroup p).sig.kind.nu (SourceGroup p).sig.dim := by
  have e : TargetGroup p.tail = SourceGroup p := by rw [TargetGroup,p.dual]
  rw [order_cons,rowOrder,e]

theorem step_range (p : Paint (x :: xs)) :
    GrowthStep (TargetGroup p).sig (SourceGroup p).sig (order p.tail) := by
  cases xs with
  | nil =>
    refine .last x ?_ (GoodParameter.parameter p).orbit.head_pos ?_ ?_ rfl
    · rw [source_kind,target_kind]
    · rw [target_kind]
      simpa only [List.sum_singleton] using painted_dimension p
    · rw [source_kind,source_dimension]
      simp
  | cons y xs =>
    exact .more _ _ _ _ (successive p) (next_order p)

theorem step_margin (p : Paint (x :: y :: xs)) :
    Analysis.ActualMargins.first (TargetGroup p).sig (SourceGroup p).sig (order p.tail) =
      (x : ℝ) - y + p.kind.delta := by
  rw [next_order,(successive p).margin,target_kind]

end BMSZ.Howe.SmoothTower
