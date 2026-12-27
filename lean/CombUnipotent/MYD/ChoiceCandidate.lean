import CombUnipotent.MYD.ChoiceSupport

/-!
# A relative choice from the first summand

Two unselected cycles at the same ordered signature are compared
without listing any primitive subsets. Match the first term of the
second cycle by its unmarked diagram in the first one. Decode the
unique possible relative choice using this term, then check the entire
list up to permutation. A false match is ruled out by the last test.
-/

namespace DualPart.Choice
open BMSZ.Orbit
open scoped symmDiff

variable {dp : DualPart} {γ δ : RootType} {τ σ : PBP} {w v : PPSet} {e f : Fin 2}
  {L R : ACResult}

def candidate (dp : DualPart) (γ : RootType) (L R : ACResult) : PPSet × Fin 2 :=
  let E := (R.headD (0,[])).2
  let F := ((L.find? fun a ↦ decide (a.2.unmark = E.unmark)).getD (0,[])).2
  decode dp γ E F

def related (dp : DualPart) (γ : RootType) (L R : ACResult) : Bool :=
  let a := candidate dp γ L R
  decide (L.Perm (onList γ a.1 a.2 R))

theorem candidate_valid (dp : DualPart) (γ : RootType) (L R : ACResult) :
    (candidate dp γ L R).1 ⊆ primitivePairs dp γ ∧
      Allowed dp γ (candidate dp γ L R).2 :=
  decode_valid dp γ _ _

private theorem matching_term {a : ℤ × ILS} (hu : L.IsMultiplicityFree)
    (ha : (a.1,transform γ w e a.2) ∈ L) :
    ((L.find? fun b ↦ decide (b.2.unmark = a.2.unmark)).getD (0,[])).2.marked =
      (transform γ w e a.2).marked := by
  cases hs : L.find? (fun b ↦ decide (b.2.unmark = a.2.unmark)) with
  | none =>
    exact ((List.find?_eq_none.mp hs) _ ha
      (decide_eq_true (transform_unmark γ w e a.2))).elim
  | some b =>
    have hb := List.mem_of_find?_eq_some hs
    have hy := List.find?_some hs
    have he : b.2.unmark = a.2.unmark := of_decide_eq_true hy
    change b.2.marked = _
    apply ACResult.support_inj hu
      ((ACResult.mem_realize hu.1 _).mpr ⟨b,hb,rfl⟩)
      ((ACResult.mem_realize hu.1 _).mpr ⟨_,ha,rfl⟩)
    rw [ILS.forget_marked,ILS.forget_marked]
    funext i
    rw [ILS.signedRows,ILS.signedRows,he,transform_unmark]

theorem candidate_eq (h : OrbitInput dp γ) (ht : (τ,∅) ∈ extended dp γ)
    (hu : L.IsMultiplicityFree) (hw : w ⊆ primitivePairs dp γ) (he : Allowed dp γ e)
    (hp : L.Perm (onList γ w e (τ.cycle ∅))) :
    candidate dp γ L (τ.cycle ∅) = (w,e) := by
  let a := (τ.cycle ∅).headD (0,[])
  have ha : a ∈ τ.cycle ∅ := by
    unfold a
    have hn := (cycle_nonzero h ht).1
    generalize τ.cycle ∅ = l at hn ⊢
    cases l with
    | nil => contradiction
    | cons _ _ => exact List.mem_cons_self
  have hb : (a.1,transform γ w e a.2) ∈ L :=
    hp.mem_iff.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  exact (decode_congr dp γ (E := a.2) rfl (matching_term hu hb)).trans
    (decode_transform h (cycle_diagram h ht ha) hw he)

theorem related_iff (h : OrbitInput dp γ) (ht : (τ,∅) ∈ extended dp γ)
    (hu : L.IsMultiplicityFree) :
    related dp γ L (τ.cycle ∅) = true ↔
      ∃ w e, w ⊆ primitivePairs dp γ ∧ Allowed dp γ e ∧
        L.Perm (onList γ w e (τ.cycle ∅)) := by
  rw [related]
  simp only [decide_eq_true_eq]
  constructor
  · intro hp
    have hc := candidate_valid dp γ L (τ.cycle ∅)
    exact ⟨_,_,hc.1,hc.2,hp⟩
  · rintro ⟨w,e,hw,he,hp⟩
    rw [candidate_eq h ht hu hw he hp]
    exact hp

theorem choice_congr (ho : ordinary γ = ordinary δ) (w : PPSet) (e : Fin 2) (L : ACResult) :
    onList γ w e L = onList δ w e L := by
  cases γ <;> cases δ <;> first | rfl | simp [ordinary] at ho

theorem allowed_congr (ho : ordinary γ = ordinary δ) (he : Allowed dp γ e) :
    Allowed dp δ e := by
  intro hn
  have hh := he hn
  cases γ <;> cases δ <;> first | exact hh | simp [ordinary,PBP.IsB] at ho hh ⊢

theorem allowed_add (he : Allowed dp γ e) (hf : Allowed dp γ f) :
    Allowed dp γ (e+f) := by
  intro hn
  by_cases he' : e = 0
  · exact hf (by simpa [he'] using hn)
  exact he he'

theorem relative (h : OrbitInput dp γ)
    (ho : ordinary δ = ordinary γ)
    (ht : (τ,w) ∈ extended dp γ) (hu : (σ,v) ∈ extended dp δ)
    (he : Allowed dp γ e) (hf : Allowed dp δ f)
    (hc : ACResult.realize ((σ.cycle v).pre f) = ACResult.realize ((τ.cycle w).pre e)) :
    related dp γ (σ.cycle ∅) (τ.cycle ∅) = true := by
  have hd := h.of_ordinary ho.symm
  have ht0 := selection_change ht (Finset.empty_subset _)
  have hu0 := selection_change hu (Finset.empty_subset _)
  rw [onList_cycle hd hu f,onList_cycle h ht e,choice_congr ho,realize_eq_iff] at hc
  have hv : v ⊆ primitivePairs dp γ := by
    apply Finset.mem_powerset.mp
    change v ∈ selections dp γ
    rw [← selections_of_ordinary ho]
    exact (extended_iff.mp hu).2
  have hw : v ∆ w ⊆ primitivePairs dp γ := by
    intro i hi
    rcases Finset.mem_symmDiff.mp hi with hi|hi
    · exact hv hi.1
    · exact selection_subset ht hi.1
  have hx := selection_change ht hw
  have hy := allowed_add (allowed_congr ho hf) he
  apply (related_iff h ht0 (σ.cycle_multiplicity ∅)).mpr
  refine ⟨_,_,hw,hy,?_⟩
  rw [← onList_cycle h hx] at hc ⊢
  have hl := cycle_width hd hu0
  rw [bvCols_of_ordinary ho] at hl
  exact (ACResult.realize_eq_iff_perm (σ.cycle_multiplicity ∅).1
    (ACResult.UnitCoeffs.pre (τ.cycle_multiplicity _).1 _) hl
    ((cycle_width h hx).pre _)).mp hc

theorem related_cycle_iff (h : OrbitInput dp γ) (ht : (τ,∅) ∈ extended dp γ) (σ : PBP) :
    related dp γ (σ.cycle ∅) (τ.cycle ∅) = true ↔
      ∃ w e, (τ,w) ∈ extended dp γ ∧ Allowed dp γ e ∧
        (σ.cycle ∅).Perm ((τ.cycle w).pre e) := by
  rw [related_iff h ht (σ.cycle_multiplicity ∅)]
  constructor
  · rintro ⟨w,e,hw,he,hp⟩
    have hm := selection_change ht hw
    exact ⟨w,e,hm,he,by rwa [onList_cycle h hm]⟩
  · rintro ⟨w,e,hw,he,hp⟩
    exact ⟨w,e,selection_subset hw,he,by rwa [← onList_cycle h hw]⟩

end DualPart.Choice
