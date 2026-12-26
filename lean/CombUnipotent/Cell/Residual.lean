import CombUnipotent.Cell.MixedRunners
import CombUnipotent.Specht.StageMultiplicity

/-! # The residual signed factor after the sign twist -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

def seed (b : Board) : Pair := (singleRow b.k,⊥)

theorem empty_col (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [← YoungDiagram.mem_iff_lt_colLen]
  simp

theorem singleRow_col (n j : ℕ) : (singleRow n).colLen j = if j < n then 1 else 0 := by
  simp only [singleRow,Orbit.column_diagram,List.getD,List.getElem?_replicate]
  split <;> rfl

theorem seed_read (b : Board) : Reads b (fun _ ↦ 0) (seed b) := by
  constructor <;> funext j <;> simp [seed,Board.L,Board.initial,Board.R,singleRow_col,empty_col]

theorem initial_iff : Reads b (fun _ ↦ 0) P ↔ P = seed b :=
  ⟨fun h ↦ h.unique (seed_read b),by rintro rfl; exact seed_read b⟩

theorem empty_card (μ : YoungDiagram) : μ.card = 0 ↔ μ = ⊥ := by
  change μ.cells.card = 0 ↔ _
  rw [Finset.card_eq_zero,← YoungDiagram.cells_bot]
  exact ⟨YoungDiagram.ext,fun h ↦ congrArg YoungDiagram.cells h⟩

theorem singleRow_card (n : ℕ) : (singleRow n).card = n := by
  rw [singleRow,Orbit.card_diagram,List.sum_replicate,smul_eq_mul,mul_one]

theorem from_empty (μ : YoungDiagram) (n : ℕ) :
    ⊥ ∈ prior false n μ ↔ μ = singleRow n := by
  rw [mem_prior,(empty_card _).mpr rfl,zero_add]
  change n = μ.card ∧ Pieri.Horizontal ⊥ μ ↔ _
  constructor
  · rintro ⟨hc,hs⟩
    have he : μ = singleRow (μ.rowLen 0) := by
      apply Pieri.rows_ext
      rintro (_|i)
      · simp [singleRow_len]
      · have := (Pieri.horizontal_rows.mp hs i).1
        rw [empty_len] at this
        simp [singleRow_len,Nat.eq_zero_of_le_zero this]
    rw [hc,congrArg YoungDiagram.card he,singleRow_card]
    exact he
  · rintro rfl
    refine ⟨(singleRow_card _).symm,fun j ↦ ?_⟩
    rw [empty_col,singleRow_col]
    split <;> simp

/-- The rank-zero paired subgroup is trivial. Append the signed
permutation group on the zero coordinates, then the ordinary
permutation groups on the nonzero weight classes. -/
def source (b : Board) (m : ℕ → ℕ) : ℕ → Source
  | 0 => (paired 0).append false false b.k
  | t+1 => (source b m t).ordinaryBlock false (m t)

def multiplicity (b : Board) (m : ℕ → ℕ) (t : ℕ) (P : Pair) :=
  (source b m t).mult P.1 P.2

theorem initial_mult (b : Board) (m : ℕ → ℕ) (P : Pair) :
    multiplicity b m 0 P = if P = seed b then 1 else 0 := by
  rw [multiplicity,source,append_left]
  have he (T : YoungDiagram) : (paired 0).mult T P.2 =
      if T = ⊥ then (if P.2 = ⊥ then 1 else 0) else 0 := by
    simp only [mult_paired,empty_card]
    split_ifs <;> grind
  simp_rw [he]
  simp only [sum_ite_eq',from_empty]
  simp only [seed,Prod.ext_iff]
  split_ifs <;> grind

end

end BMSZ.Counting.Symbols
