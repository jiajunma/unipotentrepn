import CombUnipotent.CountingProof.PieriSign

/-!
# The summation indices in Counting Propositions 8.1 and 8.2
-/

namespace BMSZ.Counting.Pieri
open Analysis (Kind)
open Orbit (Signs DualOrbit)
variable {xs : DualPart} {P Q : YoungDiagram} {s : Kind} {γ : RootType}
  {f g : DRCSymbol → Prop}

theorem card_le (h : ∀ j, P.colLen j ≤ Q.colLen j) : P.card ≤ Q.card := by
  apply Finset.card_le_card
  rintro ⟨i,j⟩ hi
  rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen] at hi ⊢
  exact hi.trans_le (h j)

theorem Chain.total (t : Chain P) :
    t.size .dot + t.size .s + t.size .r + t.size .c + t.size .d = P.card := by
  have := card_le fun j ↦ (vertical_iff.mp t.addS j).2
  have := card_le fun j ↦ (vertical_iff.mp t.addR j).2
  have := card_le fun j ↦ (t.addC j).1
  have := card_le fun j ↦ (t.addD j).1
  simp only [size]
  omega

theorem Path.dots (w : Path P Q f g) : w.amount .dot = 2 * w.left.dot.card := by
  simp [amount,Chain.size,w.base,two_mul]

theorem Path.total (w : Path P Q f g) :
    2*w.left.dot.card + w.amount .s + w.amount .r + w.amount .c + w.amount .d =
      P.card + Q.card := by
  rw [← w.dots]
  have := w.left.total
  have := w.right.total
  unfold amount
  omega

theorem Path.no_rows (w : Path P Q (onlySR a b) (onlySR e l)) :
    w.amount .c = 0 ∧ w.amount .d = 0 := by
  obtain ⟨hl,hc⟩ := sr_last w.leftOK
  obtain ⟨hr,hb⟩ := sr_last w.rightOK
  simp [amount,Chain.size,hl,hc,hr,hb]

theorem bad_size (w : BadPath P s) :
    2*w.left.dot.card + w.amount .c + w.amount .d = P.card := by
  have hs := w.leftOK.1 id
  have hr := w.leftOK.2.1 id
  have ht := w.rightOK.1 id
  have hu := w.rightOK.2.1 id
  have hz : w.amount .s = 0 ∧ w.amount .r = 0 := by
    simp [Path.amount,Chain.size,hr,hu,hs,ht]
  have hh : (Bad.half P true).card + (Bad.half P false).card = P.card := Bad.rank_shapes P
  simpa only [hz.1,hz.2,Nat.add_zero,hh] using w.total

theorem bad_quaternionic (w : BadPath P s) (hq : Orbit.quaternionic s) :
    w.amount .c = 0 ∧ w.amount .d = 0 ∧ 2*w.left.dot.card = P.card := by
  have ho : Bad.odd s = false := by cases s <;> first | contradiction | rfl
  have hf : Bad.free s = false := by simp [Bad.free,hq]
  have hr : Bad.rightC s = false := by simp [Bad.rightC,hf]
  have hc := w.leftOK.2.2.1 (show ¬Bad.odd s = true by simp [ho])
  have hd := w.leftOK.2.2.2 (show ¬Bad.free s = true by simp [hf])
  have hu := w.rightOK.2.2.1 (show ¬Bad.rightC s = true by simp [hr])
  have hv := w.rightOK.2.2.2 (by simp [onlyCD])
  have h₁ : w.amount .c = 0 := by simp [Path.amount,Chain.size,hc,hu]
  have h₂ : w.amount .d = 0 := by
    simp only [Path.amount,Chain.size]
    rw [← hd,← hv]
    simp
  exact ⟨h₁,h₂,by simpa [h₁,h₂] using bad_size w⟩

def bIndex {b : ℕ} (w : BadPath P .B) (h : P.card = b) : CartanB.BadIndex b :=
  ⟨w.left.dot.card,w.amount .c,w.amount .d,(bad_size w).trans h⟩

def gIndex (w : Ordinary γ P Q) (h : γ = .Bplus ∨ γ = .Bminus) :
    CartanB.GoodIndex (signature w).1 (signature w).2 := by
  refine ⟨w.left.dot.card,w.amount .c+w.amount .d,w.amount .r,w.amount .s,?_,?_⟩
  all_goals rcases h with rfl|rfl <;> simp [signature,w.dots] <;> omega

theorem gIndex_label (w : Ordinary γ P Q) (h : γ = .Bplus ∨ γ = .Bminus) :
    (gIndex w h).label = γ := by
  rcases h with rfl|rfl <;> simp [CartanB.GoodIndex.label,gIndex,signature,w.dots] <;> omega

theorem good_D (w : Ordinary .D P Q) :
    let m := 2*w.left.dot.card + w.amount .c + w.amount .d
    signature w = (m + 2*w.amount .r, m + 2*w.amount .s) := by
  simp [signature,w.dots]

theorem good_CM (w : Ordinary γ P Q) (h : γ = .C ∨ γ = .M) :
    let a := w.amount .s + w.amount .r
    let a' := w.amount .c + w.amount .d
    let n := 2*w.left.dot.card + a + a'
    n = P.card + Q.card ∧ signature w = (n,n) := by
  have ht := w.total
  rcases h with rfl|rfl <;> simp [signature,w.dots] <;> omega

theorem good_Cstar (w : CPath P Q) :
    signC w = (2*(w.left.dot.card+w.amount .r),2*(w.left.dot.card+w.amount .s)) := by
  simp [signC,w.dots,Nat.mul_add]

theorem good_Dstar (w : DPath P Q) :
    2*w.left.dot.card + (w.amount .s+w.amount .r) = P.card + Q.card := by
  have := w.total
  obtain ⟨_,_⟩ := w.no_rows
  omega

end BMSZ.Counting.Pieri
