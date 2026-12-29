import CombUnipotent.Howe.JointHistory
import CombUnipotent.Howe.CenterRealTransfer

/-!
# Transfer on every normalized catalog

The matrix convention on a single group is the only coordinate
condition. Both index comparisons and all simultaneous tests are
theorems. The history supplies the actual row and rank range.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open BMSZ.Theory.Paper.Howe BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (hAtlas : OscillatorChoice.SmoothAtlas b)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

open BMSZ.Howe.CenterIndex

variable (hn : NormalizedModels b t)

include hn

theorem full_indices (s z hz) :
    Set.range (b s z hz).center.incl =
      (realInvariants (t s z hz).realization : Set (b s z hz).R) :=
  indexed_center (t s z hz) (hn s z hz)

variable {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}

theorem history_transfer [LocalAssumptions (core D)] (F : Choices (forms b).stages)
    (r : RowFrame T) (hr : r ∈ (scope b hAtlas t h F).fullLifts T) : r.Transfer := by
  have e := history_lines b hAtlas t h F r hr
  change TransferAt b hAtlas t h F r at hr
  cases hr with
  | atRow i _ =>
    exact frame_transfer _ _ _ e (painted_chart b t hn i.p)
      (painted_chart b t hn i.p.tail) (painted_indices b t (full_indices b t hn) i.p)
      (painted_indices b t (full_indices b t hn) i.p.tail)

variable (c : CycleDataAt b hAtlas t h)

theorem normalized_lifts (r : RowFrame T) (hr : r ∈ (combinedList b hAtlas t h c).fullLifts T) :
    Lifts S.center A.center r.w r.w' ∧ Lifts A.center S.center r.w' r.w :=
  combined_lifts b hAtlas t h c (full_indices b t hn) r hr

theorem normalized_transfer : Transfers (combinedList b hAtlas t h c) :=
  transfer_of_normalized_indices b hAtlas t h hn c (full_indices b t hn)

theorem normalized_matched (r : RowFrame T) (hr : r ∈ (combinedList b hAtlas t h c).fullLifts T)
    (i : S.Z) (j : A.Z) :
    r.w (S.center.incl i) = r.w' (r.op.op (A.center.incl j)) ↔
      Substitution S.center A.center i j := by
  obtain ⟨_,_,_,_,e⟩ := combined_tests b hAtlas t h hn c r hr
  exact e.matched (normalized_lifts b hAtlas t h hn c r hr).1 i j

theorem normalized_equations (r : RowFrame T) (hr : r ∈ (combinedList b hAtlas t h c).fullLifts T)
    (i : S.Z) :
    ∃! y : A.R, ∃ j : A.Z, A.center.incl j = y ∧ r.w (S.center.incl i) = r.w' (r.op.op y) ∧
      A.center.character A.rows j = S.center.character S.rows i := by
  obtain ⟨_,_,_,_,e⟩ := combined_tests b hAtlas t h hn c r hr
  exact e.row_character (normalized_lifts b hAtlas t h hn c r hr).1 i

end BMSZ.Theory.GoodIntegral.Actual
