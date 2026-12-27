import CombUnipotent.MYD.ChoiceAction
import CombUnipotent.MYD.Determinant

/-!
# The cumulative action of the primitive subset

The value at a row length depends on the number of selected pairs
up through that row of the prescribed parity. This formula also
keeps track of the outer determinant separately.
-/

namespace DualPart.Choice
open BMSZ.Orbit

variable {dp : DualPart} {γ : RootType} {τ : PBP} {w v : PPSet} {j : ℕ}

def reaches (γ : RootType) (i j : ℕ) : Prop :=
  γ.pairStart j ≤ i ∧ (i - γ.pairStart j) % 2 = 0

instance (γ : RootType) (i j : ℕ) : Decidable (reaches γ i j) := by
  unfold reaches
  infer_instance

def through (γ : RootType) (w : PPSet) (i : ℕ) : ℕ :=
  (w.filter (reaches γ i)).card

def act (n : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
  if n % 2 = 0 then x else (-x.1,-x.2)

def change (γ : RootType) (w : PPSet) (E : ILS) : ILS :=
  E.mapIdx fun i ↦ act (through γ w i)

theorem act_succ (n : ℕ) (x : ℤ × ℤ) :
    act (n+1) x = (-(act n x).1,-(act n x).2) := by
  unfold act
  split_ifs <;> first | omega | simp

theorem change_insert (hn : j ∉ w) (γ : RootType) (E : ILS) :
    change γ (insert j w) E = (change γ w E).flipFrom (γ.pairStart j) := by
  simp only [change,ILS.flipFrom,List.mapIdx_mapIdx]
  apply congrArg (fun f ↦ E.mapIdx f)
  funext i x
  have ha : j ∉ w.filter (reaches γ i) := fun h ↦ hn (Finset.mem_filter.mp h).1
  by_cases hh : reaches γ i j
  · simp only [Function.comp_apply,through,Finset.filter_insert,ite_eq_left hh,
      Finset.card_insert_of_notMem ha,act_succ,ILS.flipRow,ite_eq_left (show
        γ.pairStart j ≤ i ∧ (i-γ.pairStart j)%2 = 0 from hh)]
  · simp [Function.comp_apply,through,Finset.filter_insert,hh,ILS.flipRow,
      show ¬(γ.pairStart j ≤ i ∧ (i-γ.pairStart j)%2 = 0) from hh]

theorem change_empty (γ : RootType) (E : ILS) : change γ ∅ E = E := by
  apply List.ext_getElem
  · simp [change]
  intro i hi hj
  simp [change,act,through]

theorem change_rows (γ : RootType) (w : PPSet) (E : ILS) (i : ℕ) :
    (change γ w E).markedRows i = act (through γ w i) (E.markedRows i) := by
  simp only [ILS.markedRows,change,List.getD,List.getElem?_mapIdx]
  cases E[i]? with
  | none => simp [act]
  | some z => rfl

theorem change_unmark (γ : RootType) (w : PPSet) (E : ILS) :
    (change γ w E).unmark = E.unmark := by
  apply List.ext_getElem
  · simp [ILS.unmark,change]
  intro i hi hj
  simp only [ILS.unmark,change,List.getElem_map,List.getElem_mapIdx,act]
  split <;> simp

theorem cycle_eq (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    τ.cycle w = (τ.cycle ∅).map fun t ↦ (t.1,change γ w t.2) := by
  induction w using Finset.induction_on with
  | empty => simp [change_empty]
  | @insert j w hn ih =>
    obtain ⟨hj,hw⟩ := Finset.insert_subset_iff.mp (selection_subset ht)
    have ht' := selection_change ht hw
    rw [cycle_insert h ht' hj hn,ih ht']
    simp only [ACResult.flipFrom,List.map_map,Function.comp_def,change_insert hn]

theorem pre_eq (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) (e : Fin 2) :
    (τ.cycle w).pre e =
      (τ.cycle ∅).map fun t ↦ (t.1,(change γ w t.2).innerPreTwist e) := by
  rw [cycle_eq h ht,ACResult.pre,List.map_map]
  rfl

theorem forget (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) (e : Fin 2) :
    ACResult.forgetMarks ((τ.cycle w).pre e) = (τ.cycle ∅).forgetMarks := by
  rw [pre_eq h ht e]
  fin_cases e <;>
    simp [ACResult.forgetMarks,Function.comp_def,ILS.innerPreTwist,change_unmark,
      ILS.unmark_twist]

end DualPart.Choice
