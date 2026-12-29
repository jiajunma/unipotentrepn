import CombUnipotent.Howe.History
import CombUnipotent.Howe.Registered
import CombUnipotent.Howe.ChartLength
import CombUnipotent.Theory.GoodIntegralActualRegistry

/-!
# Removing Howe inputs from the combined integral registry

Membership in the list of full lifts exhibits the previous stage and
its history. This proves the joint assertion without requiring either
preliminary instance globally. The central character transfer concerns the same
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

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)

theorem combined_joint {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}
    (r : RowFrame T) (hr : r ∈ (combinedList b t h c).fullLifts T) :
    RowFrame.Quotients T := by
  obtain ⟨a,w,e⟩ := hr
  let _ := a
  let _ := w
  exact joint_howe b t h (actualChoices b) r e

theorem combined_howe (a : OscillatorChoice.SmoothAtlas b) (P : Pair)
    (hp : P ∈ (combinedList b t h c).howePairs) : P.Howe ∧ P.Closed := by
  obtain ⟨s,z,u,hz,hu,rfl⟩ := (howe_iff b P).mp hp
  exact OscillatorChoice.real_howe b a s z u hz hu

/-- The ambient indexing set also lists signatures at which there is
no parameter. The catalog need not supply charts for those signatures. -/
def unusedCategories (M : Models) : Set Category :=
  {C | ∃ s z, ¬ Parameter.Valid s z ∧ C = category (M.atlas s z)}

def remaining (M : Models) (L : LocalData) : LocalData :=
  { L with
    howePairs := ∅
    fullLifts := fun _ ↦ ∅
    smoothCategories := L.smoothCategories ∩ unusedCategories M }

theorem restrict_remaining (M : Models) {L : LocalData} (z : LocalAssumptions L) :
    LocalAssumptions (remaining M L) where
  __ := z
  howeBilinear := vacant.howeBilinear
  howeClosure := vacant.howeClosure
  jointHowe := vacant.jointHowe
  przebinda := vacant.przebinda
  smoothFinite C hc := z.smoothFinite C hc.1

theorem combined_restore (a : OscillatorChoice.SmoothAtlas b)
    (z : LocalAssumptions (remaining M (combinedList b t h c)))
    (u : Transfers (combinedList b t h c)) : LocalAssumptions (combinedList b t h c) where
  __ := z
  howeBilinear P hp := (combined_howe b t h c a P hp).1
  howeClosure P hp := (combined_howe b t h c a P hp).2
  jointHowe := combined_joint b t h c
  przebinda := u
  smoothFinite C hc := by
    obtain ⟨s,k,rfl⟩ := hc
    by_cases e : Parameter.Valid s k
    · exact OscillatorChoice.real_length b a s k e
    exact z.smoothFinite _ ⟨⟨s,k,rfl⟩,s,k,e,rfl⟩

theorem combined_iff_real (a : OscillatorChoice.SmoothAtlas b) :
    LocalAssumptions (combinedList b t h c) ↔
      LocalAssumptions (remaining M (combinedList b t h c)) ∧
      Transfers (combinedList b t h c) :=
  ⟨fun z ↦ ⟨restrict_remaining M z,z.przebinda⟩,fun ⟨z,u⟩ ↦ combined_restore b t h c a z u⟩

end BMSZ.Theory.GoodIntegral.Actual
