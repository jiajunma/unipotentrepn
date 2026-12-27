import CombUnipotent.MYD.ChoicePivot
import CombUnipotent.MYD.ChoiceGroup

/-!
# Recovering all primitive choices from one marked summand

Each pivot row records a prefix parity, with the determinant as initial parity.
Take differences only at consecutive primitive positions. Rows at the intervening
positions can vanish and do not enter the decoder.
-/

namespace DualPart.Choice
open BMSZ.Orbit
open scoped symmDiff
variable {dp : DualPart} {γ : RootType} {E F E' F' : ILS} {w : PPSet} {e : Fin 2}

/-- The independent determinant, read only when the group has such a bit. -/
def readDet (dp : DualPart) (γ : RootType) (E F : ILS) : Fin 2 :=
  if ((γ = .Bplus ∨ γ = .Bminus) ∨ γ = .D ∧ dp ≠ []) ∧
      E.markedRows 0 ≠ F.markedRows 0 then 1 else 0

/-- Compare the two marked entries at length pairStart j + 1. -/
def readAt (γ : RootType) (E F : ILS) (j : ℕ) : ℕ :=
  if E.markedRows (γ.pairStart j) = F.markedRows (γ.pairStart j) then 0 else 1

/-- Compare with the preceding primitive position, or with the determinant
before the first primitive position. -/
def previous (p : PPSet) (e : Fin 2) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  let q := p.filter (· < j)
  if h : q.Nonempty then f (q.max' h) else e.val

/-- Use only two row functions and the primitive positions, with no search
through subsets of primitive pairs. -/
def decode (dp : DualPart) (γ : RootType) (E F : ILS) : PPSet × Fin 2 :=
  let p := primitivePairs dp γ
  let b := readDet dp γ E F
  let f := readAt γ E F
  (p.filter (fun j ↦ f j ≠ previous p b f j), b)

theorem decode_congr (dp : DualPart) (γ : RootType) (hE : E.marked = E'.marked)
    (hF : F.marked = F'.marked) : decode dp γ E F = decode dp γ E' F' := by
  have he : E.markedRows = E'.markedRows := congrArg Subtype.val hE
  have hf : F.markedRows = F'.markedRows := congrArg Subtype.val hF
  have hb : readDet dp γ E F = readDet dp γ E' F' := by simp only [readDet,he,hf]
  have ha : readAt γ E F = readAt γ E' F' := by funext j; simp only [readAt,he,hf]
  simp only [decode,ha,hb]

theorem decode_valid (dp : DualPart) (γ : RootType) (E F : ILS) :
    (decode dp γ E F).1 ⊆ primitivePairs dp γ ∧
    ((decode dp γ E F).2 ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ []) := by
  refine ⟨Finset.filter_subset _ _,?_⟩
  change readDet dp γ E F ≠ 0 → _
  unfold readDet
  split
  · next h => exact fun _ ↦ h.1
  · simp

private theorem first_unchanged (γ : RootType) (w : PPSet) (E : ILS) :
    (change γ w E).markedRows 0 = E.markedRows 0 := by
  have hz : w.filter (reaches γ 0) = ∅ := by
    ext j
    simp [reaches,(pairStart_pos γ j).not_ge]
  simp [change_rows,through,hz,act]

theorem readDet_transform (h : OrbitInput dp γ) (hd : IsDiagram dp γ E)
    (he : e ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ []) (w : PPSet) :
    readDet dp γ E (transform γ w e E) = e := by
  fin_cases e
  · simp [readDet,transform,ILS.innerPreTwist,first_unchanged]
  · have ho := he (by decide)
    have hn := hd.det_nonzero h ho
    have ha : E.markedRows 0 ≠ (-(E.markedRows 0).1,-(E.markedRows 0).2) := by
      simp only [ne_eq,Prod.ext_iff] at hn ⊢
      omega
    change readDet dp γ E (transform γ w 1 E) = 1
    have ht : (transform γ w 1 E).markedRows 0 =
        (-(E.markedRows 0).1,-(E.markedRows 0).2) := by
      simp [transform,ILS.innerPreTwist,← ILS.flipFrom_zero,ILS.flipFrom_markedRows,
        ILS.flipRow,first_unchanged]
    rw [readDet,ht,ite_eq_left ⟨ho,ha⟩]

private theorem through_at (γ : RootType) (w : PPSet) (j : ℕ) :
    through γ w (γ.pairStart j) = (w.filter (· ≤ j)).card := by
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  cases γ <;> simp [reaches,RootType.pairStart] <;> omega

private theorem transform_pivot (he : e ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ [])
    (w : PPSet) (E : ILS) (j : ℕ) :
    (transform γ w e E).markedRows (γ.pairStart j) =
      act ((w.filter (· ≤ j)).card + e.val) (E.markedRows (γ.pairStart j)) := by
  fin_cases e
  · simp [transform,ILS.innerPreTwist,change_rows,through_at]
  · have hp : γ.pairStart j % 2 = 0 := by
      rcases he (by decide) with (rfl|rfl)|⟨rfl,_⟩ <;> simp [RootType.pairStart]
    simp [transform,ILS.innerPreTwist,← ILS.flipFrom_zero,ILS.flipFrom_markedRows,
      ILS.flipRow,hp,change_rows,through_at,act_succ]

theorem readAt_transform (h : OrbitInput dp γ) (hd : IsDiagram dp γ E)
    (he : e ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ []) (w : PPSet)
    (j : ℕ) (hj : j ∈ primitivePairs dp γ) :
    readAt γ E (transform γ w e E) j = ((w.filter (· ≤ j)).card + e.val) % 2 := by
  have hn := hd.choice_nonzero h hj
  rw [readAt,transform_pivot he,act]
  simp only [ne_eq, Prod.ext_iff] at hn
  by_cases hm : ((w.filter (· ≤ j)).card + e.val) % 2 = 0
  · simp [hm]
  rw [ite_eq_right hm]
  split
  · next hx => rw [Prod.ext_iff] at hx; omega
  · omega

/-- The preceding measurement is the parity of the strict prefix.
Taking the predecessor in p rather than in w avoids using the unknown selection. -/
private theorem previous_eq {p : PPSet} {f : ℕ → ℕ} (hw : w ⊆ p)
    (hf : ∀ j ∈ p, f j = ((w.filter (· ≤ j)).card + e.val) % 2) (j : ℕ) :
    previous p e f j = ((w.filter (· < j)).card + e.val) % 2 := by
  unfold previous
  dsimp only
  split
  · next hp =>
    let a := (p.filter (· < j)).max' hp
    have ha : a ∈ p.filter (· < j) := Finset.max'_mem _ hp
    have he : w.filter (· ≤ a) = w.filter (· < j) := by
      ext i
      simp only [Finset.mem_filter]
      refine and_congr_right fun hi ↦ ?_
      exact ⟨fun h ↦ h.trans_lt (Finset.mem_filter.mp ha).2,
        fun h ↦ Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hw hi,h⟩)⟩
    rw [hf a (Finset.mem_filter.mp ha).1,he]
  · next hp =>
    have hz : w.filter (· < j) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hi
      exact hp ⟨i,Finset.mem_filter.mpr ⟨hw hm,hl⟩⟩
    simp [hz,Nat.mod_eq_of_lt e.isLt]

private theorem prefix_diff (w : PPSet) (e : Fin 2) (j : ℕ) :
    ((w.filter (· ≤ j)).card + e.val) % 2 ≠ ((w.filter (· < j)).card + e.val) % 2 ↔
      j ∈ w := by
  by_cases hj : j ∈ w
  · have h : w.filter (· ≤ j) = insert j (w.filter (· < j)) := by
      ext i
      by_cases hi : i = j
      · simp [hi,hj]
      · simp [hi,le_iff_lt_or_eq]
    rw [h,Finset.card_insert_of_notMem (by simp),iff_true_intro hj,iff_true]
    let n := (w.filter (· < j)).card
    have ha := Nat.mod_add_div (n+1+e.val) 2
    have hb := Nat.mod_add_div (n+e.val) 2
    intro he
    rw [he] at ha
    omega
  · have h : w.filter (· ≤ j) = w.filter (· < j) := by
      ext i
      by_cases hi : i = j
      · simp [hi,hj]
      · simp [hi,le_iff_lt_or_eq]
    simp [h,hj]

/-- One marked summand, compared to the same summand at the empty choice,
determines every legal primitive bit and the independent determinant bit. -/
theorem decode_transform (h : OrbitInput dp γ) (hd : IsDiagram dp γ E)
    (hw : w ⊆ primitivePairs dp γ) (he : e ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ []) :
    decode dp γ E (transform γ w e E) = (w,e) := by
  simp only [decode,readDet_transform h hd he]
  refine Prod.ext ?_ rfl
  ext j
  rw [Finset.mem_filter]
  have hf := readAt_transform h hd he w
  rw [previous_eq hw hf]
  exact ⟨fun hj ↦ (prefix_diff w e j).mp ((hf j hj.1) ▸ hj.2),
    fun hj ↦ ⟨hw hj,by rw [hf j (hw hj)]; exact (prefix_diff w e j).mpr hj⟩⟩

theorem decode_of_marked (h : OrbitInput dp γ) (hd : IsDiagram dp γ E)
    (hw : w ⊆ primitivePairs dp γ) (he : e ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ [])
    (hf : F.marked = (transform γ w e E).marked) : decode dp γ E F = (w,e) :=
  (decode_congr dp γ rfl hf).trans (decode_transform h hd hw he)

theorem transform_row_iff (γ : RootType) (w : PPSet) (e : Fin 2) (E F : ILS) (i : ℕ) :
    (transform γ w e E).markedRows i = (transform γ w e F).markedRows i ↔
      E.markedRows i = F.markedRows i := by
  have hc (X Y : ILS) (hx : X.markedRows i = Y.markedRows i) :
      (transform γ w e X).markedRows i = (transform γ w e Y).markedRows i := by
    rw [transform_rows,transform_rows,hx]
  refine ⟨fun ht ↦ ?_,hc E F⟩
  simpa only [transform_involutive γ w e E,transform_involutive γ w e F] using hc _ _ ht

/-- A common change of reference leaves the readings unchanged. -/
theorem decode_invariant (dp : DualPart) (γ : RootType) (w : PPSet) (e : Fin 2) (E F : ILS) :
    decode dp γ (transform γ w e E) (transform γ w e F) = decode dp γ E F := by
  have ha : readAt γ (transform γ w e E) (transform γ w e F) = readAt γ E F := by
    ext j
    simp only [readAt,transform_row_iff]
  have hb : readDet dp γ (transform γ w e E) (transform γ w e F) = readDet dp γ E F := by
    unfold readDet
    split_ifs <;> first | rfl | simp_all [ne_eq,transform_row_iff]
  simp only [decode,ha,hb]

/-- Two observations of the same original term recover the relative mask and bit. -/
theorem decode_difference {v : PPSet} {f : Fin 2} (h : OrbitInput dp γ)
    (hd : IsDiagram dp γ E) (hw : w ⊆ primitivePairs dp γ) (hv : v ⊆ primitivePairs dp γ)
    (he : e ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ [])
    (hf : f ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ []) :
    decode dp γ (transform γ w e E) (transform γ v f E) = (w ∆ v, e+f) := by
  rw [← decode_invariant dp γ w e,transform_involutive γ w e E,transform_comp]
  apply decode_transform h hd
  · intro j hj
    rcases Finset.mem_symmDiff.mp hj with hm | hm
    · exact hw hm.1
    · exact hv hm.1
  · intro hne
    by_cases hz : e = 0
    · exact hf (by simpa only [hz,zero_add] using hne)
    · exact he hz

/-- Literal comparison on the union of the two finite lists of row indices.
This treats trailing pairs of zeros as padding. -/
def sameRows (E F : ILS) : Bool :=
  (List.range (max E.length F.length)).all (fun i ↦ E.markedRows i == F.markedRows i)

theorem sameRows_iff : sameRows E F = true ↔ E.marked = F.marked := by
  simp only [sameRows,List.all_eq_true,List.mem_range,beq_iff_eq,ILS.marked_eq]
  refine ⟨fun h i ↦ ?_,fun h i _ ↦ h i⟩
  by_cases hi : i < max E.length F.length
  · exact h i hi
  simp [ILS.markedRows,List.getD,List.getElem?_eq_none (show E.length ≤ i by omega),
    List.getElem?_eq_none (show F.length ≤ i by omega)]

/-- One additional forward transformation rejects an unrelated target. -/
def decode? (dp : DualPart) (γ : RootType) (E F : ILS) : Option (PPSet × Fin 2) :=
  let a := decode dp γ E F
  if sameRows F (transform γ a.1 a.2 E) then some a else none

theorem decode?_congr (dp : DualPart) (γ : RootType) (hE : E.marked = E'.marked)
    (hF : F.marked = F'.marked) : decode? dp γ E F = decode? dp γ E' F' := by
  have ht (v : PPSet) (f : Fin 2) :
      (transform γ v f E).marked = (transform γ v f E').marked :=
    (transform_marked_iff γ v f E E').mpr hE
  unfold decode?
  rw [decode_congr dp γ hE hF]
  dsimp only
  split_ifs <;> first | rfl | simp_all only [sameRows_iff,not_true_eq_false]

theorem decode?_iff (h : OrbitInput dp γ) (hd : IsDiagram dp γ E) :
    decode? dp γ E F = some (w,e) ↔
      w ⊆ primitivePairs dp γ ∧ (e ≠ 0 → PBP.IsB γ ∨ γ = .D ∧ dp ≠ []) ∧
      F.marked = (transform γ w e E).marked := by
  constructor
  · intro ha
    simp only [decode?] at ha
    split at ha
    · next ht =>
      have hv := decode_valid dp γ E F
      rw [Option.some.inj ha] at hv ht
      exact ⟨hv.1,hv.2,sameRows_iff.mp ht⟩
    · contradiction
  · rintro ⟨hw,he,hf⟩
    simp [decode?,decode_of_marked h hd hw he hf,sameRows_iff,hf]

end DualPart.Choice
