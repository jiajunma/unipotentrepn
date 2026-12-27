import CombUnipotent.CountingProof.LayerCuts

/-!
# Literal strip removal and painted bipartitions

The four subdiagrams are what remains on deleting d, then c, then r,
then s. Every test uses the cells of the diagram, including for dots.
-/

open PBP.Redistribute LayerCuts LayerCuts.Cuts

namespace PaintedYoungDiagram

/-- The four residual sets are Young diagrams (Counting, Definition 2.8). -/
def paperCuts (D : PaintedYoungDiagram) : Prop :=
  ∀ k : ℕ, k < 4 → ∃ Y : YoungDiagram, ∀ i j,
    (i, j) ∈ Y ↔ (i, j) ∈ D.shape ∧ (D.paint i j).layerOrd ≤ k

theorem paperCuts_iff (D : PaintedYoungDiagram) : D.paperCuts ↔ D.layerMonotone := by
  constructor
  · intro h i j m n hi hj hmn
    by_cases hk : (D.paint m n).layerOrd < 4
    · obtain ⟨Y, hy⟩ := h _ hk
      have hm : (m, n) ∈ Y := (hy m n).mpr ⟨hmn, le_rfl⟩
      exact ((hy i j).mp (Y.isLowerSet (show (i, j) ≤ (m, n) from ⟨hi, hj⟩) hm)).2
    · have hl : (D.paint i j).layerOrd ≤ 4 := by
        cases D.paint i j <;> decide
      exact hl.trans (le_of_not_gt hk)
  · intro h k _
    exact ⟨layer D h k, fun _ _ ↦ Finset.mem_filter⟩

/-- The three tests on one painting, before any side or symbol restrictions. -/
structure PaperValid (D : PaintedYoungDiagram) : Prop where
  cuts : D.paperCuts
  row_s : NoRepeat D .s
  row_r : NoRepeat D .r
  col_c : OneColumn D .c
  col_d : OneColumn D .d

theorem PaperValid.mono {D : PaintedYoungDiagram} (h : D.PaperValid) : D.layerMonotone :=
  (paperCuts_iff D).mp h.cuts

theorem PaperValid.valid {D : PaintedYoungDiagram} (h : D.PaperValid) :
    (read D h.mono).Valid D.shape.colLen :=
  read_valid h.mono h.row_s h.row_r h.col_c h.col_d

end PaintedYoungDiagram

namespace PBP

/-- The ordinary side conditions, with uniqueness tested on each diagram. -/
structure PaperPair (γ : RootType) (P Q : PaintedYoungDiagram) : Prop where
  left : P.PaperValid
  right : Q.PaperValid
  sym_P : ∀ i j, (i, j) ∈ P.shape → (P.paint i j).allowed γ .L
  sym_Q : ∀ i j, (i, j) ∈ Q.shape → (Q.paint i j).allowed γ .R
  common : ∀ i j, ((i, j) ∈ P.shape ∧ P.paint i j = .dot) ↔
                   ((i, j) ∈ Q.shape ∧ Q.paint i j = .dot)

theorem paperPair (τ : PBP) : PaperPair τ.γ τ.P τ.Q where
  left := ⟨τ.P.paperCuts_iff.mpr τ.mono_P, fun _ _ _ h k ↦ (τ.row_s _ .L .L _ _ h k).2,
    fun _ _ _ h k ↦ (τ.row_r _ .L .L _ _ h k).2, τ.col_c_P, τ.col_d_P⟩
  right := ⟨τ.Q.paperCuts_iff.mpr τ.mono_Q, fun _ _ _ h k ↦ (τ.row_s _ .R .R _ _ h k).2,
    fun _ _ _ h k ↦ (τ.row_r _ .R .R _ _ h k).2, τ.col_c_Q, τ.col_d_Q⟩
  sym_P := τ.sym_P
  sym_Q := τ.sym_Q
  common := τ.dot_match

variable {γ : RootType} {P Q : PaintedYoungDiagram}

/-- Read the four heights in each column of both diagrams. -/
def PaperPair.table (h : PaperPair γ P Q) : Table γ P.shape Q.shape where
  left := read P h.left.mono
  right := read Q h.right.mono
  validP := h.left.valid
  validQ := h.right.valid
  allowedP := read_allowed h.left.valid h.sym_P
  allowedQ := read_allowed h.right.valid h.sym_Q
  same := by
    funext j
    apply eq_of_forall_lt_iff
    intro i
    rw [read_z, read_z]
    exact h.common i j

theorem paperPair_iff : PaperPair γ P Q ↔ ∃! τ : PBP, τ.γ = γ ∧ τ.P = P ∧ τ.Q = Q := by
  constructor
  · intro h
    let τ := (LayerCuts.decode h.table).val
    have hp : τ.P = P := draw_read P h.left.mono
    have hq : τ.Q = Q := draw_read Q h.right.mono
    exact ⟨τ, ⟨rfl, hp, hq⟩, fun _ e ↦
      PBP.ext'' e.1 (e.2.1.trans hp.symm) (e.2.2.trans hq.symm)⟩
  · rintro ⟨τ, ⟨rfl, rfl, rfl⟩, -⟩
    exact τ.paperPair

/-- Literal pairs of painted diagrams with prescribed shapes. -/
def PaperSet (γ : RootType) (μ ν : YoungDiagram) :=
  {t : PaintedYoungDiagram × PaintedYoungDiagram //
    PaperPair γ t.1 t.2 ∧ t.1.shape = μ ∧ t.2.shape = ν}

/-- Forgetting the proof of cross-side uniqueness preserves the fixed-shape count. -/
def paperEquiv (γ : RootType) (μ ν : YoungDiagram) :
    PBPSet γ μ ν ≃ PaperSet γ μ ν where
  toFun τ := ⟨(τ.val.P, τ.val.Q),
    (congrArg (fun t ↦ PaperPair t τ.val.P τ.val.Q) τ.property.1).mp τ.val.paperPair,
    τ.property.2⟩
  invFun t := by
    let h := t.property.1
    let τ := (LayerCuts.decode h.table).val
    have hp : τ.P = t.val.1 := draw_read _ h.left.mono
    have hq : τ.Q = t.val.2 := draw_read _ h.right.mono
    exact ⟨τ, rfl, congrArg PaintedYoungDiagram.shape hp |>.trans t.property.2.1,
      congrArg PaintedYoungDiagram.shape hq |>.trans t.property.2.2⟩
  left_inv τ := Subtype.ext (PBP.ext'' τ.property.1.symm (draw_read _ _) (draw_read _ _))
  right_inv t := Subtype.ext (Prod.ext (draw_read _ _) (draw_read _ _))

end PBP
