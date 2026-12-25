import CombUnipotent.CountingProof.BDRecords

/-! # Removing the first orthogonal choice, with its sign and full tail word -/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {γ : RootType} {w v : PPSet}

theorem swapB_first (hb : PBP.IsB γ) (dp : DualPart) (hz : 0 ∈ w) :
    SwapB.Rel (shapes dp γ w).1 (shapes dp γ w).2
      (shapes dp γ (w.erase 0)).1 (shapes dp γ (w.erase 0)).2 {0} := by
  refine ⟨(shapes_first_B dp hb _).trans (shapes_first_B dp hb _).symm,?_,?_⟩
  all_goals
    intro j
    by_cases hj : j = 0
    · subst j
      have h := shapes_pair dp γ w 0
      have h' := shapes_pair dp γ (w.erase 0) 0
      rcases hb with rfl | rfl <;>
        simp [leftSlot,rightSlot,pairHeights,oddRows,hz] at h h' <;> simp [h,h']
    · have e := OddSwap.away dp γ w hj
      rcases hb with rfl | rfl <;>
        simp only [leftSlot,rightSlot] at e <;> simp [hj,e]

def undoBD (hg : GoodParity dp γ) (hw : w ∈ selections dp γ) (ho : PBP.IsB γ ∨ γ = .D) :
    Paintings dp γ w ≃ Paintings dp γ (w.erase 0) :=
  if hz : 0 ∈ w then
    if hb : PBP.IsB γ then SwapB.equiv hb (swapB_first hb dp hz)
    else by
      have hd := ho.resolve_left hb
      subst γ
      exact (OddSwap.exchangeD hg hw hz).equivD
  else Equiv.cast (by rw [Finset.erase_eq_of_notMem hz])

theorem undoBD_of_absent (hg : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (ho : PBP.IsB γ ∨ γ = .D) (hn : 0 ∉ w) (t : Paintings dp γ w) :
    (undoBD hg hw ho t).val = t.val := by
  rw [undoBD,dite_eq_right hn]
  have he : ∀ {s : PPSet} (e : w = s) (hh : Paintings dp γ w = Paintings dp γ s),
      (Equiv.cast hh t).val = t.val := by
    rintro s rfl _
    rfl
  exact he (Finset.erase_eq_of_notMem hn).symm _

theorem undoBD_preserves (hg : GoodParity dp γ) (hw : w ∈ selections dp γ)
    (ho : PBP.IsB γ ∨ γ = .D) (t : Paintings dp γ w) :
    (undoBD hg hw ho t).val.signature = t.val.signature ∧
    (undoBD hg hw ho t).val.selectedTail = t.val.selectedTail := by
  by_cases hz : 0 ∈ w
  · rw [undoBD,dite_eq_left hz]
    rcases ho with hb|rfl
    · rw [dite_eq_left hb]
      exact ⟨SwapB.equiv_signature hb _ t,SwapB.equiv_tail hb _
        ((SwapB.on_shapes hb dp w).le (SwapB.initial_le hb dp)) t⟩
    · rw [dite_eq_right (by simp [PBP.IsB])]
      exact ⟨(OddSwap.exchangeD hg hw hz).signature t,(OddSwap.exchangeD hg hw hz).tail t⟩
  · rw [undoBD_of_absent hg hw ho hz]
    exact ⟨rfl,rfl⟩

abbrev BD (dp : DualPart) (b : Bool) (w : PPSet) := {τ // τ ∈ bdList dp b w}

theorem BD.ordinary_eq (t : BD dp b w) : ordinary t.val.γ = ordinary (bdLabel b) :=
  (mem_bdList.mp t.property).1

def BD.paint (t : BD dp b w) : Paintings dp t.val.γ w :=
  ⟨t.val,(mem_atSelection _ _ _ _).mp (mem_bdList.mp t.property).2⟩

def BD.pack (ho : ordinary γ = ordinary (bdLabel b)) (t : Paintings dp γ w) : BD dp b w := by
  refine ⟨t.val,mem_bdList.mpr ?_⟩
  rw [t.property.1]
  exact ⟨ho,(mem_atSelection _ _ _ _).mpr t.property⟩

abbrev BD.Change (dp : DualPart) (b : Bool) (w v : PPSet) :=
  ∀ γ, ordinary γ = ordinary (bdLabel b) → Paintings dp γ w ≃ Paintings dp γ v

def BD.applyChange (f : BD.Change dp b w v) (t : BD dp b w) : BD dp b v :=
  BD.pack t.ordinary_eq (f t.val.γ t.ordinary_eq t.paint)

theorem BD.apply_pack (f : BD.Change dp b w v) (ho : ordinary γ = ordinary (bdLabel b))
    (t : Paintings dp γ w) :
    BD.applyChange f (BD.pack ho t) = BD.pack ho (f γ ho t) := by
  rcases t with ⟨τ,rfl,_,_⟩
  rfl

def BD.change (f : BD.Change dp b w v) : BD dp b w ≃ BD dp b v where
  toFun := BD.applyChange f
  invFun := BD.applyChange (fun γ h ↦ (f γ h).symm)
  left_inv t := by
    change BD.applyChange (fun γ h ↦ (f γ h).symm) (BD.pack t.ordinary_eq (f _ t.ordinary_eq t.paint)) = _
    rw [BD.apply_pack,Equiv.symm_apply_apply]
    rfl
  right_inv t := by
    change BD.applyChange f (BD.pack t.ordinary_eq ((f _ t.ordinary_eq).symm t.paint)) = _
    rw [BD.apply_pack,Equiv.apply_symm_apply]
    rfl

def undoHead (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b)) :
    BD dp b w ≃ BD dp b (w.erase 0) :=
  BD.change fun γ ho ↦ undoBD (h.of_ordinary ho.symm).parity
    (by rw [selections_of_ordinary ho]; exact hw) (bd_orthogonal ho)

theorem undoHead_preserves (h : OrbitInput dp (bdLabel b))
    (hw : w ∈ selections dp (bdLabel b)) (t : BD dp b w) :
    (undoHead h hw t).val.signature = t.val.signature ∧
    (undoHead h hw t).val.selectedTail = t.val.selectedTail :=
  undoBD_preserves (h.of_ordinary t.ordinary_eq.symm).parity
    (by rw [selections_of_ordinary t.ordinary_eq]; exact hw) (bd_orthogonal t.ordinary_eq) t.paint

end DualPart.Counting
