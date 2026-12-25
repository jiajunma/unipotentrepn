import CombUnipotent.CountingProof.BadGL

/-! # A one-box test for the identical dots condition in Definition 8.5 -/

namespace BMSZ.Counting.Bad.Example
open Orbit

def one := diagram [1] (by apply List.Pairwise.sortedGE; simp)

theorem one_col (j : ℕ) : one.colLen j = if j = 0 then 1 else 0 := by
  rw [one,column_diagram]
  cases j <;> simp

/-- The code 0 means d, 1 means c and 2 means a dot. -/
def encode (t : Raw one .B) : Fin 3 :=
  ⟨t.1.read.z 0 + t.1.read.u 0,by
    have := t.1.read.col 0
    rw [left_col,one_col] at this
    simp only [ite_true] at this
    omega⟩

def spike (n j : ℕ) := if j = 0 then n else 0

theorem down (n : ℕ) : Antitone (spike n) := by
  intro i j h
  unfold spike
  split_ifs <;> omega

def left (i : Fin 3) : Levels (half one true) true true where
  z := spike (i.val/2)
  u := spike ((i.val+1)/2)
  downZ := down _
  downU := down _
  col j := by
    rw [left_col,one_col]
    simp only [spike,Bool.toNat_true]
    split <;> omega

def empty : Levels (half one false) false false where
  z _ := 0
  u _ := 0
  downZ := antitone_const
  downU := antitone_const
  col j := by
    rw [right_col,one_col]
    split <;> decide

def decode (i : Fin 3) : Raw one .B := ((left i).draw,empty.draw)

theorem right_inv (i : Fin 3) : encode (decode i) = i := by
  apply Fin.ext
  change (left i).draw.read.z 0 + (left i).draw.read.u 0 = i.val
  rw [Levels.read_draw]
  simp only [left,spike,ite_true]
  omega

theorem left_inv (t : Raw one .B) : decode (encode t) = t := by
  have hp : t.1.read = left (encode t) := by
    apply Levels.ext <;> funext j
    all_goals
      have hj := t.1.read.col j
      simp only [left_col,one_col] at hj
      simp only [left,spike,encode]
      split
      · subst j; simp only [ite_true] at hj; omega
      · split at hj <;> omega
  have hq : t.2.read = empty := by
    apply Levels.ext <;> funext j
    all_goals
      have hj := t.2.read.col j
      simp only [right_col,one_col] at hj
      simp only [empty]
      split at hj <;> omega
  change ((left (encode t)).draw,empty.draw) = _
  rw [← hp,← hq]
  exact Prod.ext (Ink.draw_read t.1) (Ink.draw_read t.2)

theorem one_box :
    glColumns [1,1] .Bplus = [1] ∧
    Nat.card (Raw one .B) = 3 ∧ Nat.card (Paint one .B) = 2 ∧ Nat.card (PAP one .B) = 2 := by
  have h : Valid [1] .B := by simp [Valid,odd,root,DualPart.oddRows]
  have he := lemma_9_2 (by apply List.Pairwise.sortedGE; simp) h
  have hv : glCount [1] .B = 2 := by decide
  refine ⟨rfl,?_,he.1.trans (he.2.trans hv),he.2.trans hv⟩
  exact (Nat.card_congr (show Raw one .B ≃ Fin 3 from
    ⟨encode,decode,left_inv,right_inv⟩)).trans (Nat.card_fin 3)

end BMSZ.Counting.Bad.Example
