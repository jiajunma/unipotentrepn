import CombUnipotent.Howe.History
import CombUnipotent.Theory.GoodIntegralActualGoodScope
import CombUnipotent.Howe.ChartLength
import CombUnipotent.Theory.GoodIntegralActualRegistry

/-!
# Removing Howe inputs from the combined integral registry

Membership in the list of full lifts exhibits the previous stage and
its history. This proves the joint assertion without requiring
the core instance globally. The central character transfer concerns the same
rows and remains an independent input.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter GoodOscillator

/-- The remaining transfer statement on the original rows. -/
def Transfers (L : LocalData) : Prop :=
  ∀ {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x} (r : RowFrame T),
    r ∈ L.fullLifts T → r.Transfer

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)

theorem combined_joint {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}
    (r : RowFrame T) (hr : r ∈ (combinedList b hAtlas t h c).fullLifts T) :
    RowFrame.Quotients T := by
  obtain ⟨a,e⟩ := hr
  letI := a
  exact joint_howe b hAtlas t h (actualChoices b) r e

/-- Leave precisely the transfer on the actual rows to be proved separately. -/
def remaining (L : LocalData) : LocalData :=
  { L with fullLifts := fun _ ↦ ∅ }

theorem restrict_remaining {L : LocalData} (z : LocalAssumptions L) :
    LocalAssumptions (remaining L) where
  __ := z
  przebinda := vacant.przebinda

theorem combined_restore
    (z : LocalAssumptions (remaining (combinedList b hAtlas t h c)))
    (u : Transfers (combinedList b hAtlas t h c)) : LocalAssumptions (combinedList b hAtlas t h c) where
  __ := z
  przebinda := u

theorem combined_iff_real :
    LocalAssumptions (combinedList b hAtlas t h c) ↔
      LocalAssumptions (remaining (combinedList b hAtlas t h c)) ∧
      Transfers (combinedList b hAtlas t h c) :=
  ⟨fun z ↦ ⟨restrict_remaining z,z.przebinda⟩,fun ⟨z,u⟩ ↦ combined_restore b hAtlas t h c z u⟩

end BMSZ.Theory.GoodIntegral.Actual
