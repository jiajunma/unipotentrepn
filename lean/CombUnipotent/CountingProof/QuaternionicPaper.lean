import CombUnipotent.CountingProof.PaperPainting
import CombUnipotent.CountingProof.PieriSign

/-! # Quaternionic paintings in the cell model

Construction 3.1 and 3.3 and Counting 2.8 and 2.24. The dot condition
refers to actual cells of each Young diagram. The values assigned to
grid positions outside the diagrams never contribute to a multiplicity.
-/

namespace BMSZ.Counting.Pieri
open LayerCuts LayerCuts.Cuts
variable {P Q : YoungDiagram} {f g : DRCSymbol → Prop}

/-- A pair of paper paintings with specified shapes and alphabets. -/
@[ext] structure Paper (P Q : YoungDiagram) (f g : DRCSymbol → Prop) where
  left : PaintedYoungDiagram
  right : PaintedYoungDiagram
  shapeL : left.shape = P
  shapeR : right.shape = Q
  validL : left.PaperValid
  validR : right.PaperValid
  lettersL : ∀ i j, (i,j) ∈ left.shape → f (left.paint i j)
  lettersR : ∀ i j, (i,j) ∈ right.shape → g (right.paint i j)
  dots : ∀ i j, ((i,j) ∈ left.shape ∧ left.paint i j = .dot) ↔
    ((i,j) ∈ right.shape ∧ right.paint i j = .dot)

abbrev PaperC (P Q : YoungDiagram) := Paper P Q (onlySR false false) (onlySR true true)
abbrev PaperD (P Q : YoungDiagram) := Paper P Q (onlySR true false) (onlySR false true)

namespace Paper

/-- Forbidden symbols have empty layers. -/
theorem allows {D : PaintedYoungDiagram} (h : D.PaperValid)
    (ha : ∀ i j, (i,j) ∈ D.shape → f (D.paint i j)) (T : Chain P)
    (hs : D.shape = P) (he : T.read = read D h.mono) : T.Allows f := by
  rw [Chain.allows_iff,he,← hs]
  have hv := h.valid
  have aux {a b : ℕ → ℕ} {x : DRCSymbol} (hx : x ≠ .dot)
      (hi : ∀ i j, D.paint i j = x ↔ a j ≤ i ∧ i < b j)
      (hl : ∀ j, a j ≤ b j) (hn : ¬ f x) : b = a := by
    funext j
    refine le_antisymm ?_ (hl j)
    by_contra! ht
    have hp := (hi _ j).mpr ⟨le_rfl,ht⟩
    exact hn (hp ▸ ha _ _ (D.cell_of_ne_dot hx hp))
  exact ⟨aux (by decide : DRCSymbol.s ≠ .dot) (fun _ _ ↦ read_s) (fun j ↦ (hv.col j).1),
    aux (by decide : DRCSymbol.r ≠ .dot) (fun _ _ ↦ read_r) (fun j ↦ (hv.col j).2.1),
    aux (by decide : DRCSymbol.c ≠ .dot) (fun _ _ ↦ read_c) (fun j ↦ (hv.col j).2.2.1),
    aux (by decide : DRCSymbol.d ≠ .dot) (fun _ _ ↦ read_d) (fun j ↦ (hv.col j).2.2.2.1)⟩

def toPath (a : Paper P Q f g) : Path P Q f g :=
  let hl : (read a.left a.validL.mono).Valid P.colLen := by
    simpa only [a.shapeL] using a.validL.valid
  let hr : (read a.right a.validR.mono).Valid Q.colLen := by
    simpa only [a.shapeR] using a.validR.valid
  { left := Build.chain hl
    right := Build.chain hr
    leftOK := allows a.validL a.lettersL _ a.shapeL (Build.read_chain hl)
    rightOK := allows a.validR a.lettersR _ a.shapeR (Build.read_chain hr)
    base := by
      apply Chain.col_inj
      change (Build.chain hl).read.z = (Build.chain hr).read.z
      rw [Build.read_chain,Build.read_chain]
      funext j
      apply eq_of_forall_lt_iff
      intro i
      rw [read_z,read_z]
      exact a.dots _ _ }

theorem read_left (a : Paper P Q f g) :
    a.toPath.left.read = read a.left a.validL.mono := by
  simp only [toPath,Build.read_chain]

theorem read_right (a : Paper P Q f g) :
    a.toPath.right.read = read a.right a.validR.mono := by
  simp only [toPath,Build.read_chain]

theorem draw_valid (T : Chain P) : (T.read.draw P).PaperValid :=
  ⟨(PaintedYoungDiagram.paperCuts_iff _).mpr (draw_mono T.valid),
    T.valid.unique_rows.1,T.valid.unique_rows.2,T.valid.unique_cols.1,T.valid.unique_cols.2⟩

/-- A dot is always legal in the two star alphabets. Every nonempty
successive strip supplies a permitted letter. -/
theorem draw_letters (hd : f .dot) {T : Chain P} (ht : T.Allows f)
    (i j : ℕ) (hi : (i,j) ∈ P) : f ((T.read.draw P).paint i j) := by
  rw [draw_mem (YoungDiagram.mem_iff_lt_colLen.mp hi)]
  have hm := YoungDiagram.mem_iff_lt_colLen.mp hi
  rw [Chain.allows_iff] at ht
  unfold symbol
  split_ifs
  · exact hd
  · by_contra hn; have := congrFun (ht.1 hn) j; omega
  · by_contra hn; have := congrFun (ht.2.1 hn) j; omega
  · by_contra hn; have := congrFun (ht.2.2.1 hn) j; omega
  · by_contra hn; have := congrFun (ht.2.2.2 hn) j; omega

def ofPath (hf : f .dot) (hg : g .dot) (T : Path P Q f g) : Paper P Q f g where
  left := T.left.read.draw P
  right := T.right.read.draw Q
  shapeL := rfl
  shapeR := rfl
  validL := draw_valid _
  validR := draw_valid _
  lettersL := draw_letters hf T.leftOK
  lettersR := draw_letters hg T.rightOK
  dots i j := by
    rw [← read_z (hm := draw_mono T.left.valid),← read_z (hm := draw_mono T.right.valid),
      read_draw T.left.valid,read_draw T.right.valid]
    change i < T.left.dot.colLen j ↔ i < T.right.dot.colLen j
    rw [T.base]

/-- Cell paintings and the two Pieri paths are equivalent, without
any parity or nonemptiness assumptions on the two diagrams. -/
def paths (P Q : YoungDiagram) (hf : f .dot) (hg : g .dot) :
    Paper P Q f g ≃ Path P Q f g where
  toFun := toPath
  invFun := ofPath hf hg
  left_inv a := by
    apply Paper.ext
    · change a.toPath.left.read.draw P = a.left
      rw [read_left]
      simpa only [a.shapeL] using draw_read a.left a.validL.mono
    · change a.toPath.right.read.draw Q = a.right
      rw [read_right]
      simpa only [a.shapeR] using draw_read a.right a.validR.mono
  right_inv T := by
    apply Path.ext
    · apply Chain.read_inj
      rw [read_left]
      exact read_draw T.left.valid _
    · apply Chain.read_inj
      rw [read_right]
      exact read_draw T.right.valid _

/-- All five multiplicities agree with the actual numbers of cells. -/
theorem amount (a : Paper P Q f g) (x : DRCSymbol) :
    a.toPath.amount x = a.left.countSym x + a.right.countSym x := by
  obtain ⟨U,V,rfl,rfl,hu,hv,h₁,h₂,hd⟩ := a
  let a : Paper U.shape V.shape f g := ⟨U,V,rfl,rfl,hu,hv,h₁,h₂,hd⟩
  exact congrArg₂ Nat.add (congrFun (size_read _ hu.mono a.read_left) x)
    (congrFun (size_read _ hv.mono a.read_right) x)

end Paper
end BMSZ.Counting.Pieri
