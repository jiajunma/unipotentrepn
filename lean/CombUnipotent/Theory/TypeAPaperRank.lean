import CombUnipotent.Theory.TypeAPaperShift
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The simultaneous ranks of the powers of a strict block matrix -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair.Blocks

open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock Matrix
open scoped Classical

variable {pq : Signs} (B : Blocks pq)

/-- Retain the specified input coordinates. -/
def restrictInput (X : B.Endomorphisms) (p : B.Axes → Prop) : B.Endomorphisms :=
  Matrix.of fun i j ↦ if p j then X i j else 0

def live (p : B.Axes → Prop) (n : ℕ) : Finset B.Axes :=
  Finset.univ.filter fun i ↦ n ≤ i.1.val ∧ p i

theorem rank_bound (X : B.Endomorphisms) (h : X ∈ B.band 1)
    (p : B.Axes → Prop) (n : ℕ) :
    (B.restrictInput (X^n) p).rank ≤ (B.live p n).card := by
  rw [← Matrix.rank_transpose]
  apply Matrix.rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro i hi
  funext j
  change (if p i then (X^n) j i else 0) = 0
  split
  · rename_i hp
    have h₀ : i.1.val < n := lt_of_not_ge fun hn ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn,hp⟩)
    exact B.radical_power h n j i (by omega)
  · rfl

theorem rank_shift (h : B.Alternates) (p : B.Axes → Prop) (n : ℕ) :
    (B.restrictInput (B.shift^n) p).rank = (B.live p n).card := by
  apply le_antisymm (B.rank_bound _ B.shift_strict p n)
  choose f hf using fun i : ↥(B.live p n) ↦
    B.unit_row h n i.val (Finset.mem_filter.mp i.property).2.1
  have e : (B.restrictInput (B.shift^n) p).submatrix f
      (Subtype.val : ↥(B.live p n) → B.Axes) =
      (1 : Matrix ↥(B.live p n) ↥(B.live p n) ℂ) := by
    ext i j
    rw [Matrix.one_apply,Matrix.submatrix_apply,restrictInput,Matrix.of_apply,
      ite_eq_left (Finset.mem_filter.mp j.property).2.2,hf]
    simp only [Subtype.val_inj,eq_comm]
  have ht := (B.restrictInput (B.shift^n) p).rank_submatrix_le_of_finite_width f
    (Subtype.val : ↥(B.live p n) → B.Axes)
  rwa [e,Matrix.rank_one,Fintype.card_coe] at ht

theorem maximum (h : B.Alternates) (X : B.Endomorphisms) (hx : X ∈ B.band 1)
    (p : B.Axes → Prop) (n : ℕ) :
    (B.restrictInput (X^n) p).rank ≤ (B.restrictInput (B.shift^n) p).rank :=
  (B.rank_bound X hx p n).trans_eq (B.rank_shift h p n).symm

theorem maximum_full (h : B.Alternates) (X : B.Endomorphisms) (hx : X ∈ B.band 1)
    (n : ℕ) : (X^n).rank ≤ (B.shift^n).rank := by
  have e (Y : B.Endomorphisms) : B.restrictInput Y (fun _ ↦ True) = Y := by
    ext i j
    simp [restrictInput]
  simpa only [e] using B.maximum h X hx (fun _ ↦ True) n

end BMSZ.Theory.GoodUnitary.Fair.Blocks
