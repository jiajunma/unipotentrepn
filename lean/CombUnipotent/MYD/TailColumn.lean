import CombUnipotent.CountingProof.OrthogonalSignatures

/-! # A total, executable D-column tail on B and D inputs -/

namespace DualPart
open SignatureCounts BMSZ.Orbit
variable {m : ℕ} {τ : PBP}

def emptyD := PBP.ofLegal .D (.onShape ⊥ fun _ _ ↦ .dot)
  (.onShape ⊥ fun _ _ ↦ .dot) (by decide +kernel)

theorem emptyD_mem : emptyD ∈ bdList [] false ∅ := by
  apply (mem_atSelection [] .D ∅ emptyD).mpr
  refine ⟨rfl,?_,?_⟩ <;> simp only [shapes,regular,List.mergeSort_eq_insertionSort] <;> rfl

theorem tailRows_input (m : ℕ) : OrbitInput (tailRows m) (bdLabel false) := by
  refine ⟨List.Pairwise.sortedGE (by simp [tailRows]),by simp [tailRows],?_,by simp [bdLabel],?_⟩
  · simp [tailRows,GoodParity,bdLabel,oddRows]
  · simp [tailRows]

theorem column_mem (t : ColumnD m) : t.val ∈ bdList (tailRows m) false ∅ :=
  (mem_atSelection _ _ _ _).mpr t.prop

theorem column_hasTail (t : ColumnD m) : t.val.HasTail :=
  bd_tail (tailRows_input m) (column_mem t)

theorem column_tail_info (t : ColumnD m) :
    t.val.paperTailSymbols = (List.range (m+1)).map (fun i ↦ t.val.P.paint i 0) ∧
      t.val.paperTailSymbols.length = m+1 ∧ t.val.tailExp = t.val.signature := by
  obtain ⟨hp,hq,hl⟩ := columnD_shapes t
  have hz : t.val.Q.shape.colLen 0 = 0 := by
    rw [hq]; exact Nat.eq_zero_of_not_pos fun h ↦ YoungDiagram.notMem_bot _
      (YoungDiagram.mem_iff_lt_colLen.mpr h)
  have hc : ¬t.val.correctD := by
    intro h
    have hu : t.val.P.shape.colLen 1 = t.val.Q.shape.colLen 0 + 1 := h.1
    have hm : (0,0) ∈ t.val.P.shape.shiftLeft := YoungDiagram.mem_shiftLeft.mpr
      (YoungDiagram.mem_iff_lt_colLen.mpr (by change 0 < t.val.P.shape.colLen 1; omega))
    exact YoungDiagram.notMem_bot _ (hp ▸ hm)
  have hs := t.val.isDescent_descended
  have hd : t.val.descended.depth = 0 := by
    rw [PBP.depth_zero,hs.shapeP,hs.shapeQ]
    simp [PBP.nextShapeP,PBP.nextShapeQ,t.prop.1,PBP.descentSide,hp,hq]
  have hρ := t.val.descended.isDescent_descended
  have he := PBP.empty_signature (hρ.empty hd)
  have hsig := PBP.twoStep_signature_D t.prop.1 hs hρ
  rw [he,(PBP.twoShapes t.prop.1 hs hρ).2.1,hz,← PBP.tailExp_cast] at hsig
  have heq : t.val.paperTailSymbols = (List.range (m+1)).map (fun i ↦ t.val.P.paint i 0) := by
    simp [PBP.paperTailSymbols,t.prop.1,hc,PBP.excessD,PBP.tailLen_D,hz,hl]
  refine ⟨heq,by rw [heq,List.length_map,List.length_range],?_⟩
  simpa [PBP.tag,Prod.ext_iff] using hsig.symm

theorem column_spec (t : ColumnD m) :
    t.val.tailExp ∈ (tailD (m+1)).get (tailClass t.val) := by
  rw [← (column_tail_info t).2.1]
  exact (column_hasTail t).mem_tail

/-- Every admissible exponent pair is realized by an actual legal column. -/
theorem column_exists {c : TailClass} {u : Exponent} (hu : u ∈ (tailD (m+1)).get c) :
    ∃ t : ColumnD m, tailClass t.val = c ∧ t.val.tailExp = u := by
  have he : (2*m+1-1)/2+1 = m+1 := by omega
  obtain ⟨σ,⟨hs,hc,ha,_⟩,_⟩ := (prop_11_4_coordinates (b := false) (x := 2*m+1)
    (y := 1) (dp := []) (ρ := emptyD) (c := c) (u := u) (tailRows_input m)).mpr
    ⟨by rw [he]; exact hu,emptyD_mem,by intro h; exact (by decide : ¬1 = first []) h |>.elim⟩
  exact ⟨⟨σ,(mem_atSelection _ _ _ _).mp hs⟩,hc,ha⟩

/-- The correct tail can be built by sorting letters. No enumeration of
the column orbits is used by the executable map. -/
def sortedTail (τ : PBP) :=
  τ.paperTailSymbols.mergeSort (fun x y ↦ decide (x.layerOrd ≤ y.layerOrd))

theorem sortedTail_perm (τ : PBP) : (sortedTail τ).Perm τ.paperTailSymbols :=
  List.mergeSort_perm _ _

theorem sortedTail_column (t : ColumnD m) (h : τ.paperTailSymbols.Perm t.val.paperTailSymbols) :
    sortedTail τ = (List.range (m+1)).map (fun i ↦ t.val.P.paint i 0) := by
  apply List.Perm.eq_of_pairwise (le := fun x y : DRCSymbol ↦ x.layerOrd ≤ y.layerOrd)
    (fun _ _ _ _ h k ↦ PBP.DRCSymbol.eq_of_layerOrd_eq (le_antisymm h k))
  · exact (List.pairwise_mergeSort (le := fun x y : DRCSymbol ↦ decide (x.layerOrd ≤ y.layerOrd))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ ↦ le_trans)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ ↦ le_total _ _)
      τ.paperTailSymbols).imp fun a ↦ of_decide_eq_true a
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map,List.getElem_range]
    exact t.val.mono_P i 0 j 0 hij.le le_rfl
      (YoungDiagram.mem_iff_lt_colLen.mpr (by simpa [(columnD_shapes t).2.2] using hj))
  · rw [← (column_tail_info t).1]
    exact (sortedTail_perm τ).trans h

def tailLeft (m : ℕ) (τ : PBP) : PaintedYoungDiagram :=
  .onShape (shapes (tailRows m) .D ∅).1 fun i _ ↦ (sortedTail τ).getD i .dot

def tailRight (m : ℕ) : PaintedYoungDiagram :=
  .onShape (shapes (tailRows m) .D ∅).2 fun _ _ ↦ .dot

theorem column_paints (t : ColumnD m) (h : τ.paperTailSymbols.Perm t.val.paperTailSymbols) :
    t.val.P = tailLeft m τ ∧ t.val.Q = tailRight m := by
  obtain ⟨hp,hq,hl⟩ := columnD_shapes t
  constructor
  · refine (PaintedYoungDiagram.onShape_eq_iff _ _ _).mpr ⟨t.prop.2.1,?_⟩
    intro i j hm
    cases j with
    | succ j => exact (YoungDiagram.notMem_bot _ (hp ▸ YoungDiagram.mem_shiftLeft.mpr hm)).elim
    | zero =>
      have hi : i < m + 1 := hl ▸ YoungDiagram.mem_iff_lt_colLen.mp hm
      simp [sortedTail_column t h,List.getD,hi]
  · refine (PaintedYoungDiagram.onShape_eq_iff _ _ _).mpr ⟨t.prop.2.2,?_⟩
    exact fun _ _ hm ↦ (YoungDiagram.notMem_bot _ (hq ▸ hm)).elim

theorem tailColumn_witness (ht : τ.HasTail) (hl : τ.paperTailSymbols.length = m+1) :
    ∃ t : ColumnD m, τ.paperTailSymbols.Perm t.val.paperTailSymbols := by
  have hm := ht.mem_tail
  rw [hl] at hm
  obtain ⟨t,hc,he⟩ := column_exists hm
  exact ⟨t,ht.perm_of_class (column_hasTail t) hc.symm he.symm⟩

theorem tailColumn_legal (ht : τ.HasTail) (hl : τ.paperTailSymbols.length = m+1) :
    PBP.Legal .D (tailLeft m τ) (tailRight m) := by
  obtain ⟨t,he⟩ := tailColumn_witness ht hl
  obtain ⟨hp,hq⟩ := column_paints t he
  have h := PBP.legal_of_pbp t.val
  rwa [t.prop.1,hp,hq] at h

def tailColumn (τ : PBP) (ht : τ.HasTail) (hl : τ.paperTailSymbols.length = m+1) : ColumnD m :=
  ⟨PBP.ofLegal .D (tailLeft m τ) (tailRight m) (tailColumn_legal ht hl),rfl,rfl,rfl⟩

theorem tailColumn_eq (ht : τ.HasTail) (hl : τ.paperTailSymbols.length = m+1) (t : ColumnD m)
    (h : τ.paperTailSymbols.Perm t.val.paperTailSymbols) : tailColumn τ ht hl = t := by
  obtain ⟨hp,hq⟩ := column_paints t h
  exact Subtype.ext (PBP.ext'' t.prop.1.symm hp.symm hq.symm)

theorem tailColumn_perm (ht : τ.HasTail) (hl : τ.paperTailSymbols.length = m+1) :
    τ.paperTailSymbols.Perm (tailColumn τ ht hl).val.paperTailSymbols := by
  obtain ⟨t,he⟩ := tailColumn_witness ht hl
  rwa [tailColumn_eq ht hl t he]

end DualPart
