import CombUnipotent.MYD.StandaloneLift
import CombUnipotent.MYD.MarkedCycle

/-! # Change of marking on the integral cycle group in (11.1) -/

namespace ILS

theorem markedRows_relabel (E : ILS) (γ : RootType) (i : ℕ) :
    (E.relabel γ).markedRows i = relabelRow γ i (E.markedRows i) := by
  simp only [markedRows,relabel,List.getD,List.getElem?_mapIdx]
  cases E[i]? with
  | some x => rfl
  | none => simp [relabelRow]

def changePoint (γ : RootType) (x : MarkedPoint) : MarkedPoint :=
  ⟨fun i ↦ relabelRow γ i (x.val i), by
    obtain ⟨f,E,rfl⟩ := x
    exact ⟨E.relabel γ,funext (markedRows_relabel E γ)⟩⟩

theorem change_marked (γ : RootType) (E : ILS) :
    changePoint γ E.marked = (E.relabel γ).marked :=
  (Subtype.ext (funext (markedRows_relabel E γ))).symm

theorem change_involutive (γ : RootType) : Function.Involutive (changePoint γ) := by
  rintro ⟨f,E,rfl⟩
  change changePoint γ (changePoint γ E.marked) = E.marked
  rw [change_marked,change_marked,relabel_involutive]

def changeEquiv (γ : RootType) : MarkedPoint ≃ MarkedPoint :=
  ⟨changePoint γ,changePoint γ,change_involutive γ,change_involutive γ⟩

noncomputable def changeCycle (γ : RootType) : MarkedCycle ≃ₗ[ℤ] MarkedCycle :=
  Finsupp.domLCongr (changeEquiv γ)

theorem change_coefficient (γ : RootType) (C : MarkedCycle) (x : MarkedPoint) :
    changeCycle γ C (changePoint γ x) = C x := by
  rw [changeCycle,Finsupp.domLCongr_apply,Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply]
  exact congrArg C (change_involutive γ x)

theorem change_twice (γ : RootType) (C : MarkedCycle) :
    changeCycle γ (changeCycle γ C) = C := by
  ext x
  rw [← change_involutive γ x,change_coefficient,change_coefficient,change_involutive γ x]

end ILS

theorem ACResult.realize_relabel (L : ACResult) (γ : RootType) :
    (L.relabel γ).realize = ILS.changeCycle γ L.realize := by
  simp only [realize,relabel,List.map_map,ILS.changeCycle,map_list_sum]
  congr 1
  apply List.map_congr_left
  rintro ⟨c,E⟩ _
  simp only [Function.comp_apply,Finsupp.domLCongr_single]
  rw [show ILS.changeEquiv γ E.marked = _ from ILS.change_marked γ E]

namespace PBP

theorem old_cycle_integral (τ : PBP) (w : PPSet) :
    (τ.cycle w).realize = ILS.changeCycle τ.γ (τ.oldCycle w).realize := by
  rw [cycle_from_old,ACResult.realize_relabel]

/-- This comparison permits both tags of type B and different list widths. -/
theorem old_cycle_equal {τ υ : PBP}
    (h : τ.γ = υ.γ ∨ IsB τ.γ ∧ IsB υ.γ) (w v : PPSet) :
    (τ.cycle w).realize = (υ.cycle v).realize ↔
      (τ.oldCycle w).realize = (υ.oldCycle v).realize := by
  have he : ILS.changeCycle τ.γ = ILS.changeCycle υ.γ := by
    rcases h with h|⟨a,b⟩
    · rw [h]
    rcases a with a|a <;> rcases b with b|b <;> rw [a,b] <;> rfl
  rw [old_cycle_integral,old_cycle_integral,he,(ILS.changeCycle υ.γ).injective.eq_iff]

end PBP
