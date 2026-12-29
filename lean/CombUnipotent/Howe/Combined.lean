import CombUnipotent.Howe.History
import CombUnipotent.Theory.GoodIntegralActualGoodScope
import CombUnipotent.Howe.ChartLength
import CombUnipotent.Theory.GoodIntegralActualRegistry

/-!
# Removing Howe inputs from the combined integral registry

Membership in the list of full lifts exhibits the previous stage and
its history. This proves the joint assertion without requiring
the core instance globally. The same history indexes the central
character calculation in the prescribed matrix coordinates.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter GoodOscillator

/-- The transfer statement on the original rows. -/
def Transfers (L : LocalData) : Prop :=
  ∀ {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x} (r : RowFrame T),
    r ∈ L.fullLifts T → r.Transfer

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)

theorem combined_joint {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}
    (r : RowFrame T) (hr : r ∈ (combinedList b hAtlas t h c).fullLifts T) :
    RowFrame.Quotients T := by
  obtain ⟨a,e⟩ := hr
  let := a
  exact joint_howe b hAtlas t h (actualChoices b) r e

/-- The ambient indexing set also lists signatures at which there is
no parameter. The catalog need not supply charts for those signatures. -/
def unusedCategories (M : Models) : Set Category :=
  {C | ∃ s z, ¬ Parameter.Valid s z ∧ C = category (M.atlas s z)}

def remaining (M : Models) (L : LocalData) : LocalData :=
  { L with
    smoothCategories := L.smoothCategories ∩ unusedCategories M }

theorem restrict_remaining (M : Models) {L : LocalData} (z : LocalAssumptions L) :
    LocalAssumptions (remaining M L) where
  __ := z
  smoothFinite C hc := z.smoothFinite C hc.1

theorem combined_restore
    (z : LocalAssumptions (remaining M (combinedList b hAtlas t h c))) :
    LocalAssumptions (combinedList b hAtlas t h c) where
  __ := z
  smoothFinite C hc := by
    obtain ⟨s,k,rfl⟩ := hc
    by_cases e : Parameter.Valid s k
    · exact OscillatorChoice.real_length b hAtlas s k e
    exact z.smoothFinite _ ⟨⟨s,k,rfl⟩,s,k,e,rfl⟩

theorem combined_iff_real :
    LocalAssumptions (combinedList b hAtlas t h c) ↔
      LocalAssumptions (remaining M (combinedList b hAtlas t h c)) :=
  ⟨restrict_remaining M,combined_restore b hAtlas t h c⟩

end BMSZ.Theory.GoodIntegral.Actual
