import CombUnipotent.CountingProof.SelectedCM
import CombUnipotent.CountingProof.Independence

/-! # One-step shape and boundary calculations on the full family (8.15) -/

namespace DualPart.Counting

open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {γ : RootType} {w : PPSet}
  {x y : ℕ} {τ υ ρ : PBP}

theorem descend_at (h : OrbitInput (x :: dp) γ) (ht : τ ∈ atSelection (x :: dp) γ w)
    (hn : ¬ w.HasPair γ 1) (hd : τ.IsDescent υ) :
    υ ∈ atSelection dp υ.γ (w.descend γ) := by
  obtain ⟨rfl,hP,hQ⟩ := (mem_atSelection _ _ _ _).mp ht
  have hl : τ.γ.IsLiftFrom υ.γ := hd.label.symm ▸ τ.isLiftFrom_nextType
  have he := shapes_descend (x :: dp) hl hn
  rw [h.regular,List.tail_cons] at he
  refine (mem_atSelection _ _ _ _).mpr ⟨rfl,?_,?_⟩
  · rw [hd.shapeP,PBP.nextShapeP,hP,he]
  · rw [hd.shapeQ,PBP.nextShapeQ,hQ,he]

theorem cm_descent (h : OrbitInput (x :: dp) (cmLabel b))
    (ht : τ ∈ atSelection (x :: dp) (cmLabel b) w) (hn : 0 ∉ w) (hd : τ.IsDescent υ) :
    υ ∈ bdList dp b w.descendCM := by
  have hg := ((mem_atSelection _ _ _ _).mp ht).1
  have he := descend_at h ht (by simp [PPSet.hasPair_one,hn]) hd
  have hk : (cmLabel b).IsLiftFrom υ.γ := by
    rw [← hg,hd.label]
    exact τ.isLiftFrom_nextType
  apply mem_bdList.mpr
  constructor
  · cases b <;> cases hl' : υ.γ <;>
      simp [cmLabel,bdLabel,RootType.IsLiftFrom,RootType.dualDescent,hl',ordinary] at hk ⊢
  · cases b <;> exact he

theorem bd_descent (h : OrbitInput (x :: dp) (bdLabel b))
    (ht : τ ∈ bdList (x :: dp) b w) (hd : τ.IsDescent υ) :
    υ ∈ atSelection dp (cmLabel b) w := by
  obtain ⟨he,ht⟩ := mem_bdList.mp ht
  have hn : ¬ w.HasPair τ.γ 1 := by
    rcases bd_orthogonal he with (ha|ha)|ha <;> simp [PPSet.hasPair_one,ha]
  have hs := (mem_atSelection _ _ _ _).mp (descend_at (h.of_ordinary he.symm) ht hn hd)
  have hg : υ.γ = cmLabel b := by
    rw [hd.label]
    rcases bd_cases he with ⟨rfl,ha|ha⟩|⟨rfl,ha⟩ <;>
      simp [PBP.nextType,ha,PBP.descentType,cmLabel]
  have heq : w.descend τ.γ = w := by
    rcases bd_orthogonal he with (ha|ha)|ha <;> rw [ha] <;> rfl
  rw [hg,heq] at hs
  exact (mem_atSelection _ _ _ _).mpr ⟨hg,hs.2⟩

theorem B_heights (hb : PBP.IsB γ) (ht : τ ∈ atSelection dp γ w) (hn : 0 ∉ w) :
    τ.P.shape.colLen 0 = row dp 2 / 2 ∧ τ.Q.shape.colLen 0 = row dp 1 / 2 ∧
      τ.Q.shape.colLen 1 = row dp 3 / 2 := by
  obtain ⟨_,hp,hq⟩ := (mem_atSelection _ _ _ _).mp ht
  rw [hp,hq,shapes_first_B dp hb]
  have hr := shapes_pair dp γ w 0
  rcases hb with rfl|rfl <;>
    simp [leftSlot,rightSlot,pairHeights,RootType.pairStart,oddRows,hn] at hr <;>
    exact ⟨hr.1,rfl,hr.2⟩

theorem D_heights (ht : τ ∈ atSelection dp .D w) (hn : 0 ∉ w) :
    τ.P.shape.colLen 0 = (row dp 1 + 1) / 2 ∧ τ.Q.shape.colLen 0 = (row dp 2 - 1) / 2 ∧
      τ.P.shape.colLen 1 = (row dp 3 + 1) / 2 := by
  obtain ⟨_,hp,hq⟩ := (mem_atSelection _ _ _ _).mp ht
  rw [hp,hq,shapes_first_D]
  have hr := shapes_pair dp .D w 0
  simp [leftSlot,rightSlot,pairHeights,RootType.pairStart,oddRows,hn] at hr
  exact ⟨rfl,hr.2,hr.1⟩

theorem B_bound (hb : PBP.IsB γ) (ht : τ ∈ atSelection dp γ w) :
    τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0 := by
  obtain ⟨_,hp,hq⟩ := (mem_atSelection _ _ _ _).mp ht
  rw [hp,hq]
  exact (SwapB.on_shapes hb dp w).le (SwapB.initial_le hb dp)

theorem bd_tail (h : OrbitInput (x :: dp) (bdLabel b)) (ht : τ ∈ bdList (x :: dp) b w) :
    τ.HasTail := by
  obtain ⟨he,ht⟩ := mem_bdList.mp ht
  rcases bd_orthogonal he with hb|hd
  · exact Or.inl ⟨hb,B_bound hb ht⟩
  right
  rw [hd] at ht
  have hp : 0 < row (x :: dp) 1 := by rw [row,h.regular]; exact h.head_pos
  have ha := row_le (x :: dp) (show 1 ≤ 2 by decide)
  have hc := row_le (x :: dp) (show 2 ≤ 3 by decide)
  obtain ⟨_,hu,hv⟩ := (mem_atSelection _ _ _ _).mp ht
  refine ⟨hd,?_⟩
  rw [hu,hv,shapes_first_D]
  have hr := shapes_pair (x :: dp) .D w 0
  by_cases hn : 0 ∈ w <;>
    simp [leftSlot,rightSlot,pairHeights,RootType.pairStart,oddRows,hn] at hr <;> omega

theorem cm_shape_tie (h : OrbitInput (x :: dp) (cmLabel b))
    (ht : τ ∈ atSelection (x :: dp) (cmLabel b) w) (hn : 0 ∉ w)
    (htie : x = first dp) :
    (b = false → τ.P.shape.colLen 0 = τ.Q.shape.colLen 0 + 1) ∧
    (b = true → τ.Q.shape.colLen 0 = τ.P.shape.colLen 0 ∧ 0 < τ.P.shape.colLen 0) := by
  obtain ⟨_,hp,hq⟩ := (mem_atSelection _ _ _ _).mp ht
  rw [hp,hq]
  have ha := shapes_pair (x :: dp) (cmLabel b) w 0
  have hr₁ : row (x :: dp) 1 = x := by rw [row,h.regular]; rfl
  have hr₂ : row (x :: dp) 2 = first dp := by rw [row,h.regular]; rfl
  have hh := h.head_pos
  have hx := h.head_mod
  cases b <;> simp [cmLabel,leftSlot,rightSlot,pairHeights,RootType.pairStart,oddRows,hn]
    at ha hx ⊢ <;> omega

end DualPart.Counting
