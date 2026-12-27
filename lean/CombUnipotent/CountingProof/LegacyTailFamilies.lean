import CombUnipotent.CountingProof.LegacyTailD

/-! # Infinite families on the special shapes, with the original labels -/

namespace PBP.Legacy
open DualPart Redistribute

variable {P Q : YoungDiagram} {x : DRCSymbol} {n : ℕ}

private def dots (P : YoungDiagram) : PaintedYoungDiagram := ⟨P,fun _ _ ↦ .dot,fun _ _ _ ↦ rfl⟩

private theorem outside_zero (hp : P.colLen 0 = 0) (i j : ℕ) : (i,j) ∉ P := by
  rw [YoungDiagram.mem_iff_lt_colLen]
  have := P.colLen_anti 0 j (Nat.zero_le _)
  omega

private def uniform (Q : YoungDiagram) (x : DRCSymbol) : PaintedYoungDiagram :=
  .onShape Q (fun _ _ ↦ x)

private theorem uniform_row (h : Q.colLen 1 = 0) (x y : DRCSymbol) (hy : y ≠ .dot) :
    NoRepeat (uniform Q x) y := by
  intro i j k hj hk
  have aux (l : ℕ) (hl : (uniform Q x).paint i l = y) : l = 0 := by
    have hi : i < Q.colLen l := YoungDiagram.mem_iff_lt_colLen.mp
      ((uniform Q x).cell_of_ne_dot hy hl)
    by_contra hn
    have := Q.colLen_anti 1 l (by omega)
    omega
  exact (aux j hj).trans (aux k hk).symm

private def fillB (hp : P.colLen 0 = 0) (hq : Q.colLen 1 = 0)
    (hx : x = .s ∨ x = .r) : PBP where
  γ := .Bplus
  P := dots P
  Q := uniform Q x
  sym_P _ _ _ := Or.inl rfl
  sym_Q i j hm := by
    change (if (i,j) ∈ Q then x else DRCSymbol.dot).allowed .Bplus .R
    rw [ite_eq_left (show (i,j) ∈ Q from hm)]
    simp [DRCSymbol.allowed]; tauto
  dot_match i j := by
    simp only [dots,uniform,PaintedYoungDiagram.onShape,outside_zero hp i j,false_and,false_iff]
    rcases hx with rfl|rfl <;> simp
  mono_P _ _ _ _ _ _ _ := le_rfl
  mono_Q i j k l hi hj hm := by
    have ha : (k,l) ∈ Q := hm
    have hb : (i,j) ∈ Q := Q.isLowerSet (Prod.mk_le_mk.mpr ⟨hi,hj⟩) ha
    simp [uniform,PaintedYoungDiagram.onShape,ha,hb]
  row_s := row_right (uniform_row hq x _ (by decide)) (fun _ _ ↦ by simp [dots])
  row_r := row_right (uniform_row hq x _ (by decide)) (fun _ _ ↦ by simp [dots])
  col_c_P _ _ _ h _ := by cases h
  col_d_P _ _ _ h _ := by cases h
  col_c_Q _ _ _ h _ := by rcases hx with rfl|rfl <;> simp [uniform,PaintedYoungDiagram.onShape] at h <;> split at h <;> contradiction
  col_d_Q _ _ _ h _ := by rcases hx with rfl|rfl <;> simp [uniform,PaintedYoungDiagram.onShape] at h <;> split at h <;> contradiction

/-- A positive even singleton already exhibits both possible errors of B⁺. -/
theorem family_B (hn : 0 < n) (hx : x = .s ∨ x = .r) :
    OrbitInput [2*n] .Bplus ∧
    ∃ t : Paintings [2*n] .Bplus ∅, rawB t.val = x ∧ t.val.paperTailSymbol = some .c ∧
      t.val.selectedSymbol = some .c := by
  have ho : OrbitInput [2*n] .Bplus := by
    constructor <;> simp [GoodParity,oddRows,hn]
    exact List.Pairwise.nil.sortedGE
  let P := (shapes [2*n] .Bplus ∅).1
  let Q := (shapes [2*n] .Bplus ∅).2
  have hp : P.colLen 0 = 0 ∧ Q.colLen 1 = 0 := by
    have h := shapes_pair [2*n] .Bplus ∅ 0
    rw [row,row,ho.regular] at h
    simpa [P,Q,leftSlot,rightSlot,pairHeights,oddRows,RootType.pairStart,List.getD] using h
  have hq : Q.colLen 0 = n := by
    unfold Q
    rw [shapes_first_B _ (Or.inl rfl),row,ho.regular]
    change 2*n/2 = _
    omega
  let τ := fillB hp.1 hp.2 hx
  have hl : τ.P.shape.colLen 0 < τ.Q.shape.colLen 0 := by
    change P.colLen 0 < Q.colLen 0
    omega
  have hb : IsB τ.γ := .inl rfl
  have he : bottom τ.Q = x := by
    simp only [bottom,τ,fillB,uniform,PaintedYoungDiagram.onShape,YoungDiagram.mem_iff_lt_colLen]
    exact ite_eq_left (by omega)
  have hm : missesB τ (τ.P.shape.colLen 0) :=
    ⟨hl,rfl,.inl hp.1,by rw [he]; exact hx⟩
  have hc : τ.cutB = τ.P.shape.colLen 0 := by
    change max (P.colLen 0) (Q.colLen 1) = _
    rw [hp.2,max_eq_left (Nat.zero_le _)]
    rfl
  refine ⟨ho,⟨τ,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · exact (ite_eq_right (not_le.mpr hl)).trans he
  · exact (paper_B hb hl.le).trans (by rw [ite_eq_left hm])
  · exact (selected_B hb hl.le).trans (by rw [hc,ite_eq_left hm])

private def columnD (P : YoungDiagram) : PaintedYoungDiagram :=
  .onShape P (fun _ j ↦ if j = 0 then .r else .c)

private def fillD (hp : P.colLen 1 = 1) (hq : Q.colLen 0 = 0) : PBP where
  γ := .D
  P := columnD P
  Q := dots Q
  sym_P _ _ _ := trivial
  sym_Q _ _ _ := rfl
  dot_match i j := by
    simp only [dots,columnD,PaintedYoungDiagram.onShape,outside_zero hq i j,false_and]
    split_ifs <;> simp_all
  mono_P i j k l hi hj hm := by
    have ha : (k,l) ∈ P := hm
    have hb : (i,j) ∈ P := P.isLowerSet (Prod.mk_le_mk.mpr ⟨hi,hj⟩) ha
    simp only [columnD,PaintedYoungDiagram.onShape,ite_eq_left ha,ite_eq_left hb]
    split_ifs <;> simp [DRCSymbol.layerOrd]
    omega
  mono_Q _ _ _ _ _ _ _ := le_rfl
  row_s := row_left (by
    intro i j k h
    simp only [columnD,PaintedYoungDiagram.onShape] at h
    split_ifs at h) (fun _ _ ↦ by simp [dots])
  row_r := row_left (by
    intro i j k h h'
    simp only [columnD,PaintedYoungDiagram.onShape] at h h'
    split_ifs at h h'
    omega) (fun _ _ ↦ by simp [dots])
  col_c_P j i k hi hk := by
    by_cases hj : j = 0
    · simp only [columnD,PaintedYoungDiagram.onShape,hj] at hi
      split_ifs at hi
    have h₁ : i < P.colLen j := YoungDiagram.mem_iff_lt_colLen.mp
      ((columnD P).cell_of_ne_dot (by decide : DRCSymbol.c ≠ .dot) hi)
    have h₂ : k < P.colLen j := YoungDiagram.mem_iff_lt_colLen.mp
      ((columnD P).cell_of_ne_dot (by decide : DRCSymbol.c ≠ .dot) hk)
    have hh := P.colLen_anti 1 j (by omega)
    omega
  col_d_P _ _ _ h _ := by
    simp only [columnD,PaintedYoungDiagram.onShape] at h
    split_ifs at h
  col_c_Q _ _ _ h _ := by cases h
  col_d_Q _ _ _ h _ := by cases h

/-- The pair (r,c) is present at the tie and all later letters are r.
The optional partition argument does not repair this long-tail branch. -/
theorem family_D (hn : 0 < n) :
    OrbitInput [2*n+1,1,1,1] .D ∧
    ∃ t : Paintings [2*n+1,1,1,1] .D ∅, (∀ s, rawD t.val s = .r) ∧
      t.val.paperTailSymbol = some .c ∧ t.val.selectedSymbol = some .c ∧
      t.val.printedTail.argmax DRCSymbol.layerOrd = some .c := by
  let dp := [2*n+1,1,1,1]
  have ho : OrbitInput dp .D := by
    refine ⟨List.Pairwise.sortedGE ?_,?_,?_,?_,?_⟩ <;> simp [dp,GoodParity,oddRows]
  let P := (shapes dp .D ∅).1
  let Q := (shapes dp .D ∅).2
  have hp : P.colLen 1 = 1 ∧ Q.colLen 0 = 0 := by
    have h := shapes_pair dp .D ∅ 0
    rw [row,row,ho.regular] at h
    simpa [P,Q,dp,leftSlot,rightSlot,pairHeights,oddRows,RootType.pairStart,List.getD] using h
  have hq : P.colLen 0 = n+1 := by
    unfold P
    rw [shapes_first_D,row,ho.regular]
    change (2*n+1+1)/2 = _
    omega
  let τ := fillD hp.1 hp.2
  have hl : τ.Q.shape.colLen 0 < τ.P.shape.colLen 0 := by
    change Q.colLen 0 < P.colLen 0
    omega
  have he : bottom τ.P = .r := by
    simp only [bottom,τ,fillD,columnD,PaintedYoungDiagram.onShape,YoungDiagram.mem_iff_lt_colLen]
    simp [hq]
  have hs : τ.endpointD := by
    refine ⟨?_,?_,?_,Or.inl he⟩
    · change P.colLen 1 = Q.colLen 0 + 1
      omega
    · simp [τ,fillD,columnD,PaintedYoungDiagram.onShape,YoungDiagram.mem_iff_lt_colLen,hp.1,hq]
    · simp [τ,fillD,columnD,PaintedYoungDiagram.onShape,YoungDiagram.mem_iff_lt_colLen,hp.1]
  have hm (s : Bool) : missesD τ s := by
    refine ⟨hs,he,.inr ?_⟩
    change Q.colLen 0 + 1 < P.colLen 0
    omega
  have hx : resultD τ = .c := ite_eq_left ⟨hs,he⟩
  refine ⟨ho,⟨τ,rfl,rfl,rfl⟩,fun s ↦ miss_D_value (hm s),?_,?_,?_⟩
  · exact (paper_D rfl hl).trans (congrArg some hx)
  · exact (selected_D rfl hl).trans (congrArg some hx)
  · exact (printed_D rfl hl).trans (congrArg some hx)

end PBP.Legacy
