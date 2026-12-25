import CombUnipotent.CountingProof.DescentShapes

/-! # The C and metaplectic maps of Counting §10.4 -/

namespace DualPart.Counting
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {γ : RootType} {w : PPSet}
  {x : ℕ} {τ υ ρ : PBP}

/-- The (1,2) change for M, with *all* later decisions retained. -/
theorem swapM_first (dp : DualPart) {w : PPSet} (hz : 0 ∈ w) :
    SwapM.Rel (shapes dp .M w).1 (shapes dp .M w).2
      (shapes dp .M (w.erase 0)).1 (shapes dp .M (w.erase 0)).2 {0} := by
  constructor <;> intro i j <;>
    have h := shapes_pair dp .M w j <;>
    have h' := shapes_pair dp .M (w.erase 0) j
  all_goals
    by_cases hj : j = 0
    · subst j
      simp [leftSlot,rightSlot,pairHeights,oddRows,hz] at h h'
      simp [YoungDiagram.mem_iff_lt_colLen,h,h']
    · have e := OddSwap.away dp .M w hj
      simp only [leftSlot,rightSlot] at e
      simp [YoungDiagram.mem_iff_lt_colLen,hj,e]

/-- Shape change before naive descent, (10.6). -/
noncomputable def undoCM (hg : GoodParity dp (cmLabel b))
    (hw : w ∈ selections dp (cmLabel b)) :
    Paintings dp (cmLabel b) w ≃ Paintings dp (cmLabel b) (w.erase 0) :=
  if hz : 0 ∈ w then by
    cases b with
    | false => exact (pairShiftC hg hw hz).symm
    | true => exact SwapM.equiv (swapM_first dp hz)
  else Equiv.cast (by rw [Finset.erase_eq_of_notMem hz])

theorem undoCM_of_absent (hg : GoodParity dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b))
    (hn : 0 ∉ w) (t : Paintings dp (cmLabel b) w) :
    (undoCM hg hw t).val = t.val := by
  rw [undoCM,dite_eq_right hn]
  have he : ∀ {s : PPSet} (e : w = s) (hh : Paintings dp (cmLabel b) w =
      Paintings dp (cmLabel b) s), (Equiv.cast hh t).val = t.val := by
    rintro s rfl _
    rfl
  exact he (Finset.erase_eq_of_notMem hn).symm _

noncomputable def cmDescend (hg : GoodParity dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b))
    (t : Paintings dp (cmLabel b) w) : PBP :=
  (undoCM hg hw t).val.descended

theorem cmDescend_of_absent (hg : GoodParity dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b))
    (hn : 0 ∉ w) (t : Paintings dp (cmLabel b) w) : cmDescend hg hw t = t.val.descended := by
  rw [cmDescend,undoCM_of_absent hg hw hn]

theorem cm_inj {P Q : YoungDiagram} (δ : RootType) (hd : δ = .C ∨ δ = .M) :
    Function.Injective (fun t : PBPSet δ P Q ↦ t.val.descended) := by
  intro t u he
  have h := t.val.isDescent_descended
  have k := u.val.isDescent_descended
  change t.val.descended = u.val.descended at he
  rw [← he] at k
  rcases hd with rfl|rfl
  · have hs : Q.shiftLeft ≤ P := by
      rintro ⟨i,j⟩ hi
      apply YoungDiagram.mem_iff_lt_colLen.mpr
      have hl := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_shiftLeft.mp hi)
      rw [← t.property.2.2] at hl
      have hu := t.val.Q_colLen_succ_le_dotScolLen_C t.property.1 j
      rw [← t.property.2.1]
      exact hl.trans_le (hu.trans (PBP.dotScolLen_le_colLen t.val.P t.val.mono_P j))
    apply descentCD_injective hs
    exact Subtype.ext (((PBP.C_descent t hs).unique h).trans (k.unique (PBP.C_descent u hs)))
  · apply descentMB_injective P Q t u
    exact ((PBP.M_descent t.property.1).unique h).trans (k.unique (PBP.M_descent u.property.1))

theorem cmDescend_injective (hg : GoodParity dp (cmLabel b)) (hw : w ∈ selections dp (cmLabel b)) :
    Function.Injective (cmDescend hg hw) := by
  intro t u he
  apply (undoCM hg hw).injective
  apply cm_inj (cmLabel b) (by cases b <;> simp [cmLabel])
  exact he

theorem cm_no_s (h : OrbitInput (x :: dp) (cmLabel b))
    (ht : τ ∈ atSelection (x :: dp) (cmLabel b) w) (hn : 0 ∉ w) (hd : τ.IsDescent υ)
    (he : x = first dp) : tailClass υ ≠ .SS := by
  have hh : υ.HasTail := by
    cases dp with
    | nil => exact (h.head_pos.ne' he).elim
    | cons z ds => exact bd_tail (cm_orbit_tail h) (cm_descent h ht hn hd)
  obtain ⟨y,hy⟩ := hh.symbol
  have hz : y ≠ .dot := fun e ↦ υ.paperTail_no_dot
    (List.argmax_mem (f := DRCSymbol.layerOrd) (show υ.paperTailSymbol = some .dot from e ▸ hy))
  have hg := ((mem_atSelection _ _ _ _).mp ht).1
  obtain ⟨hc,hm⟩ := cm_shape_tie h ht hn he
  have hs : y ≠ .s := by
    cases b with
    | false => exact PBP.balanced_symbol_C hg hd (hc rfl) hh hy
    | true => exact PBP.balanced_symbol_M hg hd (hm rfl).1 (hm rfl).2 hh hy
  cases y <;> simp_all only [tailClass,ne_eq,reduceCtorEq,not_true_eq_false,not_false_eq_true]

theorem cmDescend_mem (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (t : Paintings (x :: dp) (cmLabel b) w) :
    cmDescend h.parity hw t ∈ bdList dp b w.descendCM ∧
      (x = first dp → tailClass (cmDescend h.parity hw t) ≠ .SS) := by
  let u := undoCM h.parity hw t
  have hu := (mem_atSelection _ _ _ _).mpr u.property
  have hn := Finset.notMem_erase 0 w
  have he : PPSet.descendCM (w.erase 0) = w.descendCM := by
    ext j; simp [PPSet.mem_descendCM]
  change u.val.descended ∈ _ ∧ (x = first dp → tailClass u.val.descended ≠ .SS)
  refine ⟨?_,cm_no_s h hu hn u.val.isDescent_descended⟩
  rw [← he]
  exact cm_descent h hu hn u.val.isDescent_descended

end DualPart.Counting
