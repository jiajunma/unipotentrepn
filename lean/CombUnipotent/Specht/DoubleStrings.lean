import CombUnipotent.Specht.DoubleBranch
import CombUnipotent.Orbit.NeutralTriple

/-! # Read every paired Cartan coordinate directly from the two even Jordan strings -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

open Orbit StringSpace

/-- Here μ is the transpose of the diagram of string lengths,
taking one representative of each pair. -/
def Halves (μ P : YoungDiagram) := ∀ j, μ.colLen j = 2 * P.colLen j

variable {μ : YoungDiagram}

def position (h : Halves μ P) (c : ↥P.cells) (b : Bool) : ↥μ.cells := by
  let d := P.colLen c.val.2
  have hi : c.val.1 < d := YoungDiagram.mem_iff_lt_colLen.mp c.prop
  refine ⟨(if b then d + c.val.1 else d - 1 - c.val.1,c.val.2),?_⟩
  rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,h]
  dsimp only [d] at *
  split <;> omega

def label (h : Halves μ P) (d : ↥μ.cells) : ↥P.cells × Bool := by
  let r := P.colLen d.val.2
  have hi : d.val.1 < 2 * r := (YoungDiagram.mem_iff_lt_colLen.mp d.prop).trans_eq (h _)
  refine (⟨(if d.val.1 < r then r - 1 - d.val.1 else d.val.1 - r,d.val.2),?_⟩,
    decide (r ≤ d.val.1))
  rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen]
  dsimp only [r] at *
  split <;> omega

def positions (h : Halves μ P) : (↥P.cells × Bool) ≃ ↥μ.cells where
  toFun x := position h x.1 x.2
  invFun := label h
  left_inv := by
    rintro ⟨c,b⟩
    have hi : c.val.1 < P.colLen c.val.2 := YoungDiagram.mem_iff_lt_colLen.mp c.prop
    cases b <;> simp [position,label,Subtype.ext_iff,Prod.ext_iff]
    split_ifs <;> omega
  right_inv d := by
    have hi : d.val.1 < μ.colLen d.val.2 := YoungDiagram.mem_iff_lt_colLen.mp d.prop
    rw [h] at hi
    apply Subtype.ext
    simp [position,label,Prod.ext_iff]
    split_ifs <;> omega

/-- The integer attached to a cell is exactly the neutral eigenvalue
on the corresponding divided power vector. -/
def stringWeight (d : ↥μ.cells) : ℤ := (μ.colLen d.val.2 : ℤ) - 1 - 2 * d.val.1

theorem string_eigen (d : ↥μ.cells) :
    ∃ j : Fin (μ.colLen d.val.2 - 1 + 1), j.val = d.val.1 ∧ twice j = stringWeight d := by
  have hi : d.val.1 < μ.colLen d.val.2 := YoungDiagram.mem_iff_lt_colLen.mp d.prop
  refine ⟨⟨d.val.1,by omega⟩,rfl,?_⟩
  simp only [twice,stringWeight]
  omega

theorem weight_position (h : Halves μ P) (c : ↥P.cells) (b : Bool) :
    stringWeight (position h c b) = if b then -(2 * (c.val.1 : ℤ) + 1)
      else 2 * (c.val.1 : ℤ) + 1 := by
  have hi : c.val.1 < P.colLen c.val.2 := YoungDiagram.mem_iff_lt_colLen.mp c.prop
  cases b <;> simp [stringWeight,position,h _] <;> omega

/-- Keep one member of each pair of opposite weights, independently
in each copy of each string. -/
def signed (h : Halves μ P) (e : Letters n → Bool) (a : Letters n) :=
  stringWeight (position h (t a.1) (e a))

theorem signed_weight (h : Halves μ P) (e : Letters n → Bool) : Weight t (signed t h e) := by
  intro i
  rw [signed,weight_position,row]
  split <;> omega

theorem signed_count (h : Halves μ P) (e : Letters n → Bool) :
    negatives (signed t h e) = #(univ.filter fun a ↦ e a = true) := by
  refine congrArg Finset.card (filter_congr fun a _ ↦ ?_)
  rw [signed,weight_position]
  cases e a <;> simp <;> omega

/-- On the doubled diagram no weight is omitted or used twice, including
when the choice of sign differs between the two copies of a string. -/
def full (h : Halves μ P) (e : Letters n → Bool) :
    (Letters n × Bool) ≃ (↥μ.cells × Bool) where
  toFun a := (positions h (t a.1.1,xor (e a.1) a.2),a.1.2)
  invFun d :=
    let z := (positions h).symm d.1
    let a := (t.symm z.1,d.2)
    (a,xor (e a) z.2)
  left_inv := by
    rintro ⟨⟨i,c⟩,b⟩
    simp
  right_inv := by
    rintro ⟨d,c⟩
    simp

theorem full_spectrum (h : Halves μ P) (e : Letters n → Bool) (a : Letters n) (b : Bool) :
    stringWeight (full t h e (a,b)).1 = if b then -signed t h e a else signed t h e a := by
  change stringWeight (position h (t a.1) (xor (e a) b)) = _
  rw [signed,weight_position,weight_position]
  cases e a <;> cases b <;> simp

end BMSZ.Counting.Diagonal
