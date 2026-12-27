import CombUnipotent.MYD.NaiveDescent
import CombUnipotent.MYD.PairShift

/-!
# Integer coordinates for a painting (Counting Definition 2.8)

In each column record the heights through dot, s, r, c. The vertical
strips of s and r interlace adjacent column heights. The horizontal
strips of c and d increase each column height by at most one.
-/

namespace LayerCuts

open PBP.Redistribute

@[ext] structure Cuts where
  z : ℕ → ℕ
  t : ℕ → ℕ
  r : ℕ → ℕ
  c : ℕ → ℕ

namespace Cuts

structure Valid (A : Cuts) (n : ℕ → ℕ) : Prop where
  col : ∀ j, A.z j ≤ A.t j ∧ A.t j ≤ A.r j ∧ A.r j ≤ A.c j ∧ A.c j ≤ n j ∧
    A.c j ≤ A.r j + 1 ∧ n j ≤ A.c j + 1
  next : ∀ j, A.t (j+1) ≤ A.z j ∧ A.r (j+1) ≤ A.t j ∧ A.c (j+1) ≤ A.c j

def Allowed (A : Cuts) (n : ℕ → ℕ) (γ : RootType) (l : Side) : Prop :=
  (¬ DRCSymbol.s.allowed γ l → A.t = A.z) ∧
  (¬ DRCSymbol.r.allowed γ l → A.r = A.t) ∧
  (¬ DRCSymbol.c.allowed γ l → A.c = A.r) ∧
  (¬ DRCSymbol.d.allowed γ l → n = A.c)

variable {A : Cuts} {μ : YoungDiagram} {D : PaintedYoungDiagram} {hm : D.layerMonotone}
  {γ : RootType} {l : Side} {n : ℕ → ℕ} {i j : ℕ}

def layer (D : PaintedYoungDiagram) (hm : D.layerMonotone) (k : ℕ) : YoungDiagram where
  cells := D.shape.cells.filter fun a ↦ (D.paint a.1 a.2).layerOrd ≤ k
  isLowerSet := by
    intro ⟨a,b⟩ ⟨i,j⟩ hle h
    simp only [Finset.mem_coe,Finset.mem_filter,YoungDiagram.mem_cells] at h ⊢
    exact ⟨D.shape.isLowerSet hle h.1, (hm _ _ _ _ hle.1 hle.2 h.1).trans h.2⟩

theorem lt_layer {k : ℕ} :
    i < (layer D hm k).colLen j ↔ (i,j) ∈ D.shape ∧ (D.paint i j).layerOrd ≤ k := by
  rw [← YoungDiagram.mem_iff_lt_colLen]
  exact Finset.mem_filter

def read (D : PaintedYoungDiagram) (hm : D.layerMonotone) : Cuts :=
  ⟨(layer D hm 0).colLen, (layer D hm 1).colLen,
   (layer D hm 2).colLen, (layer D hm 3).colLen⟩

theorem read_z : i < (read D hm).z j ↔ (i,j) ∈ D.shape ∧ D.paint i j = .dot := by
  change i < (layer D hm 0).colLen j ↔ _
  rw [lt_layer]
  cases D.paint i j <;> simp [DRCSymbol.layerOrd]

theorem read_t : i < (read D hm).t j ↔ (i,j) ∈ D.shape ∧ (D.paint i j).layerOrd ≤ 1 :=
  lt_layer

theorem read_le_r : i < (read D hm).r j ↔ (i,j) ∈ D.shape ∧ (D.paint i j).layerOrd ≤ 2 :=
  lt_layer

theorem read_le_c : i < (read D hm).c j ↔ (i,j) ∈ D.shape ∧ (D.paint i j).layerOrd ≤ 3 :=
  lt_layer

theorem read_s : D.paint i j = .s ↔ (read D hm).z j ≤ i ∧ i < (read D hm).t j := by
  rw [← not_lt,read_z,read_t]
  have hs := D.cell_of_ne_dot (i := i) (j := j) (x := .s) (by decide)
  rw [YoungDiagram.mem_cells] at hs
  cases h : D.paint i j <;> simp [h,DRCSymbol.layerOrd] at hs ⊢; assumption

theorem read_r : D.paint i j = .r ↔ (read D hm).t j ≤ i ∧ i < (read D hm).r j := by
  rw [← not_lt,read_t,read_le_r]
  have hs := D.cell_of_ne_dot (i := i) (j := j) (x := .r) (by decide)
  rw [YoungDiagram.mem_cells] at hs
  cases h : D.paint i j <;> simp [h,DRCSymbol.layerOrd] at hs ⊢; assumption

theorem read_c : D.paint i j = .c ↔ (read D hm).r j ≤ i ∧ i < (read D hm).c j := by
  rw [← not_lt,read_le_r,read_le_c]
  have hs := D.cell_of_ne_dot (i := i) (j := j) (x := .c) (by decide)
  rw [YoungDiagram.mem_cells] at hs
  cases h : D.paint i j <;> simp [h,DRCSymbol.layerOrd] at hs ⊢; assumption

theorem read_d : D.paint i j = .d ↔ (read D hm).c j ≤ i ∧ i < D.shape.colLen j := by
  rw [← not_lt,read_le_c,← YoungDiagram.mem_iff_lt_colLen]
  have hs := D.cell_of_ne_dot (i := i) (j := j) (x := .d) (by decide)
  rw [YoungDiagram.mem_cells] at hs
  cases h : D.paint i j <;> simp [h,DRCSymbol.layerOrd] at hs ⊢; assumption

private theorem mono_layer {a b : ℕ} (h : a ≤ b) :
    (layer D hm a).colLen j ≤ (layer D hm b).colLen j := by
  apply le_of_forall_lt
  intro i hi
  exact lt_layer.mpr ⟨(lt_layer.mp hi).1,(lt_layer.mp hi).2.trans h⟩

private theorem strip_row {a b : ℕ → ℕ} {x : DRCSymbol}
    (h : NoRepeat D x) (ha : Antitone a) (hb : Antitone b)
    (he : ∀ i j, D.paint i j = x ↔ a j ≤ i ∧ i < b j) (j : ℕ) :
    b (j+1) ≤ a j := by
  by_contra! hn
  have h₁ := (he _ j).mpr ⟨le_rfl,hn.trans_le (hb (Nat.le_succ j))⟩
  have h₂ := (he _ (j+1)).mpr ⟨ha (Nat.le_succ j),hn⟩
  exact Nat.ne_of_lt (Nat.lt_succ_self j) (h _ _ _ h₁ h₂)

private theorem strip_col {a b : ℕ → ℕ} {x : DRCSymbol}
    (h : OneColumn D x) (he : ∀ i j, D.paint i j = x ↔ a j ≤ i ∧ i < b j) (j : ℕ) :
    b j ≤ a j + 1 := by
  by_contra! hn
  have h₁ := (he _ j).mpr ⟨le_rfl,lt_trans (Nat.lt_succ_self _) hn⟩
  have h₂ := (he _ j).mpr ⟨Nat.le_succ _,hn⟩
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (h j _ _ h₁ h₂)

theorem read_valid (hm : D.layerMonotone) (hs : NoRepeat D .s) (hr : NoRepeat D .r)
    (hc : OneColumn D .c) (hd : OneColumn D .d) :
    (read D hm).Valid D.shape.colLen where
  col j := by
    refine ⟨mono_layer (by decide : 0 ≤ 1),mono_layer (by decide : 1 ≤ 2),
      mono_layer (by decide : 2 ≤ 3),?_,strip_col hc (fun _ _ ↦ read_c) j,
      strip_col hd (fun _ _ ↦ read_d) j⟩
    exact le_of_forall_lt fun _ h ↦ YoungDiagram.mem_iff_lt_colLen.mp (read_le_c.mp h).1
  next j := by
    have anti (k : ℕ) : Antitone (layer D hm k).colLen :=
      fun _ _ h ↦ (layer D hm k).colLen_anti _ _ h
    exact ⟨strip_row hs (anti 0) (anti 1) (fun _ _ ↦ read_s) j,
      strip_row hr (anti 1) (anti 2) (fun _ _ ↦ read_r) j,anti 3 (Nat.le_succ j)⟩

theorem read_allowed (h : (read D hm).Valid D.shape.colLen)
    (hs : ∀ i j, (i,j) ∈ D.shape → (D.paint i j).allowed γ l) :
    (read D hm).Allowed D.shape.colLen γ l := by
  have aux {a b : ℕ → ℕ} {x : DRCSymbol} (hx : x ≠ .dot)
      (he : ∀ i j, D.paint i j = x ↔ a j ≤ i ∧ i < b j)
      (hl : ∀ j, a j ≤ b j) (hn : ¬ x.allowed γ l) : b = a := by
    funext j
    refine le_antisymm ?_ (hl j)
    by_contra! ht
    have hp := (he _ j).mpr ⟨le_rfl,ht⟩
    have hu := hs _ _ (D.cell_of_ne_dot hx hp)
    exact hn (hp ▸ hu)
  exact ⟨aux (by decide : DRCSymbol.s ≠ .dot) (fun _ _ ↦ read_s) (fun j ↦ (h.col j).1),
    aux (by decide : DRCSymbol.r ≠ .dot) (fun _ _ ↦ read_r) (fun j ↦ (h.col j).2.1),
    aux (by decide : DRCSymbol.c ≠ .dot) (fun _ _ ↦ read_c) (fun j ↦ (h.col j).2.2.1),
    aux (by decide : DRCSymbol.d ≠ .dot) (fun _ _ ↦ read_d) (fun j ↦ (h.col j).2.2.2.1)⟩

theorem Valid.anti (h : A.Valid n) :
    Antitone A.z ∧ Antitone A.t ∧ Antitone A.r ∧ Antitone A.c := by
  refine ⟨antitone_nat_of_succ_le ?_,antitone_nat_of_succ_le ?_,
    antitone_nat_of_succ_le ?_,antitone_nat_of_succ_le (fun j ↦ (h.next j).2.2)⟩
  all_goals intro j; have := h.col j; have := h.col (j+1); have := h.next j; omega

def symbol (A : Cuts) (i j : ℕ) : DRCSymbol :=
  if i < A.z j then .dot else if i < A.t j then .s else
  if i < A.r j then .r else if i < A.c j then .c else .d

def draw (A : Cuts) (μ : YoungDiagram) := PaintedYoungDiagram.onShape μ A.symbol

theorem draw_mem (hi : i < μ.colLen j) : (A.draw μ).paint i j = A.symbol i j :=
  ite_eq_left (YoungDiagram.mem_iff_lt_colLen.mpr hi)

theorem draw_mono (h : A.Valid μ.colLen) : (A.draw μ).layerMonotone := by
  intro i j a b hi hj hb
  have ha : (a,b) ∈ μ := hb
  have he : (i,j) ∈ μ := μ.isLowerSet (Prod.mk_le_mk.mpr ⟨hi,hj⟩) ha
  rw [draw_mem (YoungDiagram.mem_iff_lt_colLen.mp he),
      draw_mem (YoungDiagram.mem_iff_lt_colLen.mp ha)]
  obtain ⟨hz,ht,hr,hc⟩ := h.anti
  have := hz hj
  have := ht hj
  have := hr hj
  have := hc hj
  have := h.col j
  unfold symbol
  split_ifs <;> simp only [DRCSymbol.layerOrd] <;> omega

theorem read_draw (h : A.Valid μ.colLen) (hm : (A.draw μ).layerMonotone) :
    read (A.draw μ) hm = A := by
  apply Cuts.ext <;> funext j <;> apply eq_of_forall_lt_iff <;> intro i
  all_goals
    have := h.col j
    rw [read]
    simp only [lt_layer,show (A.draw μ).shape = μ from rfl,YoungDiagram.mem_iff_lt_colLen]
    by_cases hi : i < μ.colLen j
    · rw [draw_mem hi]; unfold symbol
      split_ifs <;> simp only [DRCSymbol.layerOrd] <;> omega
    · omega

theorem draw_read (D : PaintedYoungDiagram) (hm : D.layerMonotone) :
    (read D hm).draw D.shape = D := by
  refine PaintedYoungDiagram.ext' rfl ?_
  funext i j
  by_cases hi : (i,j) ∈ D.shape
  · rw [draw_mem (YoungDiagram.mem_iff_lt_colLen.mp hi)]
    simp only [symbol,read_z,read_t,read_le_r,read_le_c,hi]
    cases D.paint i j <;> rfl
  · exact ((read D hm).draw D.shape).paint_outside i j hi |>.trans (D.paint_outside _ _ hi).symm

theorem Valid.unique_rows (h : A.Valid μ.colLen) :
    NoRepeat (A.draw μ) .s ∧ NoRepeat (A.draw μ) .r := by
  have aux {x : DRCSymbol} {a b : ℕ → ℕ} (ha : Antitone a) (hn : ∀ j, b (j+1) ≤ a j)
      (he : ∀ i j, (A.draw μ).paint i j = x ↔ a j ≤ i ∧ i < b j) :
      NoRepeat (A.draw μ) x := by
    have le (i j k) (hj : (A.draw μ).paint i j = x) (hk : (A.draw μ).paint i k = x) :
        k ≤ j := by
      by_contra! hlt
      have hl : b k ≤ a j := by
        obtain _|k := k
        · omega
        · exact (hn k).trans (ha (by omega))
      exact ((he i k).mp hk).2.not_ge (hl.trans ((he i j).mp hj).1)
    exact fun i j k hj hk ↦ le_antisymm (le i k j hk hj) (le i j k hj hk)
  constructor
  · apply aux h.anti.1 (fun j ↦ (h.next j).1)
    intro i j
    rw [read_s (hm := draw_mono h),read_draw h]
  · apply aux h.anti.2.1 (fun j ↦ (h.next j).2.1)
    intro i j
    rw [read_r (hm := draw_mono h),read_draw h]

theorem Valid.unique_cols (h : A.Valid μ.colLen) :
    OneColumn (A.draw μ) .c ∧ OneColumn (A.draw μ) .d := by
  constructor
  · intro j i k hi hk
    rw [read_c (hm := draw_mono h),read_draw h] at hi hk
    have := h.col j
    omega
  · intro j i k hi hk
    rw [read_d (hm := draw_mono h),read_draw h] at hi hk
    change _ ∧ i < μ.colLen j at hi
    change _ ∧ k < μ.colLen j at hk
    have := h.col j
    omega

theorem draw_allowed (hs : A.Allowed μ.colLen γ l)
    (i j : ℕ) (hi : (i,j) ∈ μ) : ((A.draw μ).paint i j).allowed γ l := by
  rw [draw_mem (YoungDiagram.mem_iff_lt_colLen.mp hi)]
  have hm := YoungDiagram.mem_iff_lt_colLen.mp hi
  unfold symbol
  split_ifs
  · exact dot_allowed
  · by_contra hn; have := congrFun (hs.1 hn) j; omega
  · by_contra hn; have := congrFun (hs.2.1 hn) j; omega
  · by_contra hn; have := congrFun (hs.2.2.1 hn) j; omega
  · by_contra hn; have := congrFun (hs.2.2.2 hn) j; omega

end Cuts
end LayerCuts

namespace LayerCuts

open PBP.Redistribute Cuts

/-- The two tables on a fixed pair of Young diagrams. -/
@[ext] structure Table (γ : RootType) (P Q : YoungDiagram) where
  left : Cuts
  right : Cuts
  validP : left.Valid P.colLen
  validQ : right.Valid Q.colLen
  allowedP : left.Allowed P.colLen γ .L
  allowedQ : right.Allowed Q.colLen γ .R
  same : left.z = right.z

variable {γ : RootType} {P Q : YoungDiagram}

def encode (τ : PBPSet γ P Q) : Table γ P Q :=
  let v := τ.val
  have hp := read_valid v.mono_P (fun _ _ _ h k ↦ (v.row_s _ .L .L _ _ h k).2)
    (fun _ _ _ h k ↦ (v.row_r _ .L .L _ _ h k).2) v.col_c_P v.col_d_P
  have hq := read_valid v.mono_Q (fun _ _ _ h k ↦ (v.row_s _ .R .R _ _ h k).2)
    (fun _ _ _ h k ↦ (v.row_r _ .R .R _ _ h k).2) v.col_c_Q v.col_d_Q
  { left := read v.P v.mono_P
    right := read v.Q v.mono_Q
    validP := by rw [← τ.property.2.1]; exact hp
    validQ := by rw [← τ.property.2.2]; exact hq
    allowedP := by
      simpa only [show v.P.shape = P from τ.property.2.1, show v.γ = γ from τ.property.1]
        using read_allowed hp v.sym_P
    allowedQ := by
      simpa only [show v.Q.shape = Q from τ.property.2.2, show v.γ = γ from τ.property.1]
        using read_allowed hq v.sym_Q
    same := by
      funext j
      apply eq_of_forall_lt_iff
      intro i
      rw [read_z,read_z]
      exact v.dot_match i j }

private theorem rows {U V : PaintedYoungDiagram} {x : DRCSymbol}
    (hx : x = .s ∨ x = .r)
    (hu : ∀ i j, (i,j) ∈ U.shape → (U.paint i j).allowed γ .L)
    (hv : ∀ i j, (i,j) ∈ V.shape → (V.paint i j).allowed γ .R)
    (hp : NoRepeat U x) (hq : NoRepeat V x) : OneRow U V x := by
  have ha : ¬ x.allowed γ .L ∨ ¬ x.allowed γ .R := by
    rcases hx with rfl|rfl <;> cases γ <;> decide
  have hd : x ≠ .dot := by rcases hx with rfl|rfl <;> decide
  rcases ha with hn|hn
  · apply row_right hq
    intro i j he
    have h := hu _ _ (U.cell_of_ne_dot hd he)
    exact hn (he ▸ h)
  · apply row_left hp
    intro i j he
    have h := hv _ _ (V.cell_of_ne_dot hd he)
    exact hn (he ▸ h)

def decode (T : Table γ P Q) : PBPSet γ P Q :=
  ⟨{ γ := γ
     P := T.left.draw P
     Q := T.right.draw Q
     sym_P := draw_allowed T.allowedP
     sym_Q := draw_allowed T.allowedQ
     dot_match := by
       intro i j
       rw [← read_z (hm := draw_mono T.validP),← read_z (hm := draw_mono T.validQ),
         read_draw T.validP,read_draw T.validQ,T.same]
     mono_P := draw_mono T.validP
     mono_Q := draw_mono T.validQ
     row_s := rows (Or.inl rfl) (draw_allowed T.allowedP) (draw_allowed T.allowedQ)
       T.validP.unique_rows.1 T.validQ.unique_rows.1
     row_r := rows (Or.inr rfl) (draw_allowed T.allowedP) (draw_allowed T.allowedQ)
       T.validP.unique_rows.2 T.validQ.unique_rows.2
     col_c_P := T.validP.unique_cols.1
     col_c_Q := T.validQ.unique_cols.1
     col_d_P := T.validP.unique_cols.2
     col_d_Q := T.validQ.unique_cols.2 },rfl,rfl,rfl⟩

@[simp] theorem encode_decode (T : Table γ P Q) : encode (decode T) = T := by
  exact Table.ext (read_draw T.validP (draw_mono T.validP))
    (read_draw T.validQ (draw_mono T.validQ))

@[simp] theorem decode_encode (τ : PBPSet γ P Q) : decode (encode τ) = τ := by
  rcases τ with ⟨τ,rfl,rfl,rfl⟩
  exact Subtype.ext (PBP.ext'' rfl (draw_read τ.P τ.mono_P) (draw_read τ.Q τ.mono_Q))

def tableEquiv (γ : RootType) (P Q : YoungDiagram) :
    PBPSet γ P Q ≃ Table γ P Q :=
  ⟨encode,decode,decode_encode,encode_decode⟩

end LayerCuts
