import CombUnipotent.CountingProof.AStrip

/-! # Real general linear paintings, Counting Definitions 2.8 and 2.11 -/

namespace BMSZ.TypeA
open LayerCuts PBP.Redistribute

variable {μ : YoungDiagram} {D : PaintedYoungDiagram} {i j : ℕ}

def colCount (D : PaintedYoungDiagram) (x : DRCSymbol) (j : ℕ) : ℕ :=
  (D.shape.cells.filter fun a ↦ a.2 = j ∧ D.paint a.1 a.2 = x).card

theorem dot_height (h : D.layerMonotone) (j : ℕ) :
    colCount D .dot j = (Cuts.read D h).z j := by
  change _ = (Cuts.layer D h 0).colLen j
  rw [YoungDiagram.colLen_eq_card]
  unfold colCount
  congr 1
  ext ⟨i,k⟩
  simp only [Finset.mem_filter,YoungDiagram.mem_cells,YoungDiagram.col,Cuts.layer]
  cases D.paint i k <;> simp [DRCSymbol.layerOrd]

structure LinearOK (D : PaintedYoungDiagram) : Prop where
  mono : D.layerMonotone
  colors : ∀ i j, D.paint i j = .dot ∨ D.paint i j = .c ∨ D.paint i j = .d
  c : OneColumn D .c
  d : OneColumn D .d
  even : ∀ j, colCount D .dot j % 2 = 0

abbrev AR (μ : YoungDiagram) := {D : PaintedYoungDiagram // D.shape = μ ∧ LinearOK D}

theorem LinearOK.cuts (h : LinearOK D) : (Cuts.read D h.mono).Valid D.shape.colLen := by
  apply Cuts.read_valid h.mono _ _ h.c h.d
  · intro i j k hj
    rcases h.colors i j with he|he|he <;> simp [he] at hj
  · intro i j k hj
    rcases h.colors i j with he|he|he <;> simp [he] at hj

theorem LinearOK.layers (h : LinearOK D) :
    (Cuts.read D h.mono).t = (Cuts.read D h.mono).z ∧
      (Cuts.read D h.mono).r = (Cuts.read D h.mono).z := by
  constructor <;> funext j <;> apply eq_of_forall_lt_iff <;> intro i
  · rw [Cuts.read_t,Cuts.read_z]
    rcases h.colors i j with he|he|he <;> simp [he,DRCSymbol.layerOrd]
  · rw [Cuts.read_le_r,Cuts.read_z]
    rcases h.colors i j with he|he|he <;> simp [he,DRCSymbol.layerOrd]

theorem LinearOK.even_part (h : LinearOK D) (j : ℕ) :
    (Cuts.read D h.mono).z j = 2 * ((Cuts.read D h.mono).c j / 2) := by
  have hc := h.cuts.col j
  rw [h.layers.2] at hc
  have he := h.even j
  rw [dot_height h.mono] at he
  omega

def AR.erase (a : AR μ) : Strip μ := by
  refine ⟨Cuts.layer a.val a.property.2.mono 3,?_⟩
  intro j
  have h := a.property.2.cuts.col j
  rw [show a.val.shape.colLen j = μ.colLen j from congrArg (fun ν : YoungDiagram ↦ ν.colLen j) a.property.1] at h
  exact ⟨h.2.2.2.1,h.2.2.2.2.2⟩

namespace Strip

def dots (s : Strip μ) (j : ℕ) := 2 * (s.val.colLen j / 2)

def table (s : Strip μ) : Cuts := ⟨s.dots,s.dots,s.dots,s.val.colLen⟩

theorem valid (s : Strip μ) : s.table.Valid μ.colLen where
  col j := by
    have := s.property j
    simp only [table,dots]
    omega
  next j := by
    have := s.val.colLen_anti j (j+1) (by omega)
    simp only [table,dots]
    omega

theorem legal (s : Strip μ) : LinearOK (s.table.draw μ) where
  mono := Cuts.draw_mono s.valid
  colors i j := by
    by_cases hi : i < μ.colLen j
    · rw [Cuts.draw_mem hi]
      by_cases hz : i < s.dots j <;> by_cases hc : i < s.val.colLen j <;>
        simp [table,Cuts.symbol,hz,hc]
    · exact Or.inl ((s.table.draw μ).paint_outside i j (mt YoungDiagram.mem_iff_lt_colLen.mp hi))
  c := s.valid.unique_cols.1
  d := s.valid.unique_cols.2
  even j := by
    rw [dot_height (Cuts.draw_mono s.valid),Cuts.read_draw s.valid]
    simp [table,dots]

def paint (s : Strip μ) : AR μ := ⟨s.table.draw μ,rfl,s.legal⟩

theorem erase_paint (s : Strip μ) : s.paint.erase = s := by
  have he : s.paint.erase.val.colLen = s.val.colLen :=
    congrArg Cuts.c (Cuts.read_draw s.valid s.legal.mono)
  apply Subtype.ext
  ext ⟨i,j⟩
  simp [YoungDiagram.mem_iff_lt_colLen,he]

end Strip

namespace AR

theorem read_table (a : AR μ) : Cuts.read a.val a.property.2.mono = a.erase.table := by
  have he : (Cuts.read a.val a.property.2.mono).z = a.erase.dots :=
    funext (a.property.2.even_part)
  exact Cuts.ext he (a.property.2.layers.1.trans he) (a.property.2.layers.2.trans he) rfl

theorem paint_erase (a : AR μ) : a.erase.paint = a := by
  apply Subtype.ext
  change a.erase.table.draw μ = a.val
  rw [← a.read_table]
  exact (congrArg (Cuts.read a.val a.property.2.mono).draw a.property.1.symm).trans
    (Cuts.draw_read a.val a.property.2.mono)

/-- Character of the j-th GL factor in (2.4), including repeated rows. -/
def sign (a : AR μ) (j : ℕ) : Bool := decide (a.val.paint (μ.colLen j - 1) j = .d)

theorem sign_iff (a : AR μ) (j : ℕ) :
    a.sign j = true ↔ a.erase.val.colLen j < μ.colLen j := by
  rw [sign,decide_eq_true_eq,Cuts.read_d (hm := a.property.2.mono),a.read_table,a.property.1]
  change a.erase.val.colLen j ≤ μ.colLen j - 1 ∧ _ ↔ _
  omega

theorem sign_inj : Function.Injective (sign (μ := μ)) := by
  intro a b he
  have hs : a.erase = b.erase := by
    apply Subtype.ext
    ext ⟨i,j⟩
    have ha := a.erase.property j
    have hb := b.erase.property j
    have hi := a.sign_iff j
    rw [he,b.sign_iff] at hi
    simp only [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen]
    omega
  rw [← a.paint_erase,← b.paint_erase,hs]

end AR

def realStrip (μ : YoungDiagram) : AR μ ≃ Strip μ :=
  ⟨AR.erase,Strip.paint,AR.paint_erase,Strip.erase_paint⟩

def realEquiv (μ : YoungDiagram) : AR μ ≃ CutsA μ :=
  (realStrip μ).trans (stripEquiv μ)

instance (μ : YoungDiagram) : Finite (AR μ) := Finite.of_equiv _ (realEquiv μ).symm

theorem card_real (μ : YoungDiagram) :
    Nat.card (AR μ) = ∏ i : Fin (μ.colLen 0), (multiplicity μ i + 1) :=
  (Nat.card_congr (realStrip μ)).trans (strip_card μ)

end BMSZ.TypeA
