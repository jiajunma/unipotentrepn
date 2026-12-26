import CombUnipotent.Specht.DoubleStrings
import CombUnipotent.Orbit.HalfColumns

/-! # Full spectra of paired partitions before and after the parity split -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

open Orbit

variable {μ δ : YoungDiagram}

def Repeated (μ δ : YoungDiagram) :=
  ∀ j b : ℕ, b ≤ 1 → δ.colLen (2*j+b) = μ.colLen j

theorem repeated_all {b : DualPart} (hs : b.SortedGE) :
    Repeated (diagram b hs) (diagram (glRaw [] b) (glRaw_sorted _ _)) := by
  intro j r hr
  rw [column_diagram,column_diagram,HalfFlag.repeated hs j hr]

def repeatCell (h : Repeated μ δ) (z : ↥μ.cells × Bool) : ↥δ.cells := by
  refine ⟨(z.1.val.1,2*z.1.val.2+z.2.toNat),?_⟩
  rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,h _ _ (by cases z.2 <;> decide)]
  exact YoungDiagram.mem_iff_lt_colLen.mp z.1.prop

theorem half_col (h : Repeated μ δ) (j : ℕ) : δ.colLen j = μ.colLen (j/2) := by
  have he := h (j/2) (j%2) (by omega)
  rwa [show 2*(j/2)+j%2 = j by omega] at he

def readCell (h : Repeated μ δ) (d : ↥δ.cells) : ↥μ.cells × Bool := by
  refine (⟨(d.val.1,d.val.2/2),?_⟩,decide (d.val.2%2 = 1))
  rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen,← half_col h]
  exact YoungDiagram.mem_iff_lt_colLen.mp d.prop

def repeatEquiv (h : Repeated μ δ) : (↥μ.cells × Bool) ≃ ↥δ.cells where
  toFun := repeatCell h
  invFun := readCell h
  left_inv := by
    rintro ⟨c,_|_⟩ <;> simp [repeatCell,readCell,Prod.ext_iff,Subtype.ext_iff]
    omega
  right_inv d := by
    rcases Nat.mod_two_eq_zero_or_one d.val.2 with he|he <;>
      simp [repeatCell,readCell,he,Subtype.ext_iff,Prod.ext_iff] <;> omega

theorem repeat_weight (h : Repeated μ δ) (z : ↥μ.cells × Bool) :
    stringWeight (repeatEquiv h z) = stringWeight z.1 := by
  change ((δ.colLen (2*z.1.val.2+z.2.toNat) : ℤ) - 1 - 2*z.1.val.1) = _
  rw [h _ _ (by cases z.2 <;> decide)]
  rfl

/-- Actual column j in the transposed diagram is the whole Jordan
string of the j-th row. The two sign choices recover its full spectrum. -/
theorem full_weight (h : Halves μ P) (hd : Repeated μ δ) (e : Letters n → Bool) :
    ∃ f : (Letters n × Bool) ≃ ↥δ.cells, ∀ a b,
      stringWeight (f (a,b)) = if b then -signed t h e a else signed t h e a := by
  refine ⟨(full t h e).trans (repeatEquiv hd),fun a b ↦ ?_⟩
  rw [Equiv.trans_apply,repeat_weight,full_spectrum]

end BMSZ.Counting.Diagonal
