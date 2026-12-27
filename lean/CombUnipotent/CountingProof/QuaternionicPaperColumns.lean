import CombUnipotent.CountingProof.QuaternionicPaper

/-! # The symbols and signatures of the two quaternionic column models

In D* the left diagram may have one more column than the right. Its
remaining cells must all be s. No padding of the paper input is needed.
-/

namespace BMSZ.Counting.Pieri
open LayerCuts LayerCuts.Cuts Quaternionic
open Orbit (Signs)
variable {n : ℕ} {P Q : YoungDiagram} {i j : ℕ}

def paperC (hp : Bound n P) (hq : Bound n Q) : PaperC P Q ≃ CData P Q n :=
  ((Paper.paths _ _ (f := onlySR false false) (g := onlySR true true) trivial trivial).trans
    (middleEquivC _ _)).trans (dataC hp hq)

def paperD (hp : Bound (n+1) P) (hq : Bound n Q) : PaperD P Q ≃ DData P Q n :=
  ((Paper.paths _ _ (f := onlySR true false) (g := onlySR false true) trivial trivial).trans
    (middleEquivD _ _)).trans (dataD hp hq)

theorem paperC_t (hp : Bound n P) (hq : Bound n Q) (a : PaperC P Q) (k : Fin n) :
    (paperC hp hq a).t k = (read a.right a.validR.mono).t k.val :=
  congrFun (congrArg Cuts.t (Paper.read_right a)) k.val

theorem paperD_t (hp : Bound (n+1) P) (hq : Bound n Q) (a : PaperD P Q) (k : Fin n) :
    (paperD hp hq a).t k = (read a.left a.validL.mono).z k.val :=
  congrFun (congrArg Cuts.z (Paper.read_left a)) k.val

theorem paperC_left (a : PaperC P Q) (hi : (i,j) ∈ P) : a.left.paint i j = .dot := by
  have h := a.lettersL i j (by rw [a.shapeL]; exact hi)
  cases he : a.left.paint i j <;> simp [he,onlySR] at h ⊢

theorem paperC_right (hp : Bound n P) (hq : Bound n Q) (a : PaperC P Q)
    (k : Fin n) (hi : (i,k.val) ∈ Q) :
    a.right.paint i k.val = (paperC hp hq a).rightSymbol k i := by
  have hq' : (i,k.val) ∈ a.right.shape := by rwa [a.shapeR]
  have hx := a.lettersR _ _ hq'
  have hd : i < columns P n k ↔ a.right.paint i k.val = .dot := by
    rw [columns,← YoungDiagram.mem_iff_lt_colLen]
    exact ⟨fun h ↦ ((a.dots _ _).mp ⟨by rwa [a.shapeL],paperC_left a h⟩).2,
      fun h ↦ by simpa only [a.shapeL] using ((a.dots _ _).mpr ⟨hq',h⟩).1⟩
  simp only [CStar.rightSymbol,paperC_t,read_t,hd,hq']
  cases he : a.right.paint i k.val <;> simp [he,onlySR,DRCSymbol.layerOrd] at hx ⊢

theorem paperD_left (hp : Bound (n+1) P) (hq : Bound n Q) (a : PaperD P Q)
    (k : Fin n) (hi : (i,k.val) ∈ P) :
    a.left.paint i k.val = (paperD hp hq a).symbol .L k i := by
  have hp' : (i,k.val) ∈ a.left.shape := by rwa [a.shapeL]
  have hx := a.lettersL _ _ hp'
  simp only [DStar.symbol,paperD_t,read_z]
  cases he : a.left.paint i k.val <;> simp [he,onlySR,hp'] at hx ⊢

theorem paperD_right (hp : Bound (n+1) P) (hq : Bound n Q) (a : PaperD P Q)
    (k : Fin n) (hi : (i,k.val) ∈ Q) :
    a.right.paint i k.val = (paperD hp hq a).symbol .R k i := by
  have hq' : (i,k.val) ∈ a.right.shape := by rwa [a.shapeR]
  have hx := a.lettersR _ _ hq'
  simp only [DStar.symbol,paperD_t,read_z,a.dots]
  cases he : a.right.paint i k.val <;> simp [he,onlySR,hq'] at hx ⊢

/-- In particular this includes the entire first column if n = 0. -/
theorem paperD_last (hq : Bound n Q) (a : PaperD P Q) (hj : n ≤ j) (hi : (i,j) ∈ P) :
    a.left.paint i j = .s := by
  have hp' : (i,j) ∈ a.left.shape := by rwa [a.shapeL]
  have hx := a.lettersL _ _ hp'
  have hd : a.left.paint i j ≠ .dot := by
    intro he
    have hh := ((a.dots _ _).mp ⟨hp',he⟩).1
    rw [a.shapeR,YoungDiagram.mem_iff_lt_colLen,hq _ hj] at hh
    exact Nat.not_lt_zero _ hh
  cases he : a.left.paint i j <;> simp [he,onlySR] at hx hd ⊢

def Paper.count {f g : DRCSymbol → Prop} (a : Paper P Q f g) (x : DRCSymbol) :=
  a.left.countSym x + a.right.countSym x

/-- The full symbol formula in (3.3), prior to eliminating c,d. -/
def cellSignC (a : PaperC P Q) : Signs :=
  (a.count .dot + 2 * a.count .r + a.count .c + a.count .d,
   a.count .dot + 2 * a.count .s + a.count .c + a.count .d)

def cellSignD (a : PaperD P Q) : Signs :=
  let m := a.left.shape.card + a.right.shape.card
  (m,m)

theorem cellSignC_path (a : PaperC P Q) : cellSignC a = signC a.toPath := by
  have h₁ := sr_last a.toPath.leftOK
  have h₂ := sr_last a.toPath.rightOK
  have hc : a.count .c = 0 := by
    rw [Paper.count,← Paper.amount]
    simp [Path.amount,Chain.size,h₁.1,h₁.2,h₂.1,h₂.2]
  have hd : a.count .d = 0 := by
    rw [Paper.count,← Paper.amount]
    simp [Path.amount,Chain.size,h₁.2,h₂.2]
  rw [cellSignC,hc,hd]
  simp only [add_zero,signC,Paper.amount,Paper.count]

theorem cellSignD_path (a : PaperD P Q) : cellSignD a = signD a.toPath := by
  simp only [cellSignD,a.shapeL,a.shapeR,signD]

theorem paperC_sign (hp : Bound n P) (hq : Bound n Q) (a : PaperC P Q) :
    (paperC hp hq a).sign = cellSignC a :=
  (sign_readC hp hq a.toPath).trans (cellSignC_path a).symm

theorem paperD_sign (hp : Bound (n+1) P) (hq : Bound n Q) (a : PaperD P Q) :
    (paperD hp hq a).signature = cellSignD a :=
  (sign_readD hp hq a.toPath).trans (cellSignD_path a).symm

end BMSZ.Counting.Pieri
