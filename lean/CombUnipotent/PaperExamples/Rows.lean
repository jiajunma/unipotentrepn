import CombUnipotent.CountingProof.PaperPainting
import CombUnipotent.MYD.CheckPaint
import CombUnipotent.Signature

/-!
# Reading the printed paintings by rows

The input lists are the individual rows in the papers, read from the top
left corner. Every cell is preserved. The finite test below is equivalent
to deletion of the four strips in the order d, c, r, s with the prescribed
row and column uniqueness conditions.
-/

namespace BMSZ.PaperExamples
open PaintedYoungDiagram PBP.Redistribute DRCSymbol

abbrev Rows := List (List DRCSymbol)

def read (t : Rows) (i j : ℕ) : DRCSymbol := (t.getD i []).getD j .dot

def draw (t : Rows) (h : (t.map List.length).SortedGE := by decide) : PaintedYoungDiagram :=
  onShape (YoungDiagram.ofRowLens _ h) (read t)

variable {t : Rows} {h : (t.map List.length).SortedGE}

theorem mem_draw {i j : ℕ} :
    (i,j) ∈ (draw t h).shape ↔ ∃ hi : i < t.length, j < t[i].length := by
  simp [draw,onShape,YoungDiagram.mem_ofRowLens]

theorem draw_cell {i j : ℕ} (hi : i < t.length) (hj : j < t[i].length) :
    (draw t h).paint i j = t[i][j] := by
  have hm : (i,j) ∈ (draw t h).shape := mem_draw.mpr ⟨hi,hj⟩
  change (if (i,j) ∈ (draw t h).shape then read t i j else .dot) = _
  rw [ite_eq_left hm]
  simp [read,List.getD,hi,hj]

theorem draw_shape (hp : ∀ r ∈ t, 0 < r.length) :
    (draw t h).shape.rowLens = t.map List.length := by
  exact YoungDiagram.rowLens_ofRowLens_eq_self (hw := h) (by simpa using hp)

abbrev Row (D : PaintedYoungDiagram) (x : DRCSymbol) : Prop :=
  ∀ a ∈ D.shape.cells, ∀ b ∈ D.shape.cells, a.1 = b.1 →
    D.paint a.1 a.2 = x → D.paint b.1 b.2 = x → a.2 = b.2

theorem row_iff (D : PaintedYoungDiagram) (x : DRCSymbol) (hx : x ≠ .dot) :
    Row D x ↔ NoRepeat D x := by
  constructor
  · intro hr i j k hj hk
    exact hr (i,j) (D.cell_of_ne_dot hx hj) (i,k) (D.cell_of_ne_dot hx hk) rfl hj hk
  · rintro hr ⟨i,j⟩ _ ⟨k,l⟩ _ (e : i = k)
    subst k
    exact hr i j l

abbrev Checks (D : PaintedYoungDiagram) : Prop :=
  D.Layers ∧ Row D .s ∧ Row D .r ∧ D.Column .c ∧ D.Column .d

set_option synthInstance.maxSize 1024 in
instance checksDecidable (D : PaintedYoungDiagram) : Decidable (Checks D) := by
  unfold Checks Layers Row Column
  infer_instance

theorem checks_iff (D : PaintedYoungDiagram) : Checks D ↔ D.PaperValid := by
  rw [Checks,layers_iff,← paperCuts_iff,row_iff _ .s (by decide),row_iff _ .r (by decide),
    column_iff _ .c (by decide),column_iff _ .d (by decide)]
  exact ⟨fun ⟨ha,hb,hc,hd,he⟩ ↦ ⟨ha,hb,hc,hd,he⟩,
    fun h ↦ ⟨h.cuts,h.row_s,h.row_r,h.col_c,h.col_d⟩⟩

/-- The single valid painting and the three exclusions in Counting 2.10. -/
theorem counting_2_10 :
    (draw [[dot,dot,dot,dot,r],[dot,r,d],[s,r],[d,d]]).PaperValid ∧
    ¬ (draw [[d,c]]).PaperValid ∧ ¬ (draw [[c,d],[c]]).PaperValid ∧
    ¬ (draw [[dot,s,s,r,d],[r,c]]).PaperValid := by
  simp only [← checks_iff]
  decide +kernel

end BMSZ.PaperExamples
