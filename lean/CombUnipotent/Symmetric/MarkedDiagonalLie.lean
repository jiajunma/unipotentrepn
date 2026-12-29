import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.Defs

/-! # The full diagonal Lie algebra and the rank one coordinate projections -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis ι K V) {a b : End K V}

def Diagonal (a : End K V) : Prop := ∀ i, ∃ c : K, a (B i) = c • B i

theorem diagonal_commute (ha : Diagonal B a) (hb : Diagonal B b) : Commute a b := by
  show a * b = b * a
  apply B.ext
  intro i
  obtain ⟨x, hx⟩ := ha i
  obtain ⟨y, hy⟩ := hb i
  change a (b (B i)) = b (a (B i))
  rw [hx, hy, map_smul, map_smul, hx, hy, smul_smul, smul_smul, mul_comm]

theorem diagonal_lie_zero (ha : Diagonal B a) (hb : Diagonal B b) : ⁅a, b⁆ = 0 := by
  rw [Ring.lie_def, (diagonal_commute B ha hb).eq, sub_self]

def diagonalLie : LieSubalgebra K (End K V) where
  carrier := {a | Diagonal B a}
  zero_mem' := fun i ↦ ⟨0, (zero_smul K (B i)).symm⟩
  add_mem' := by
    intro a b ha hb i
    obtain ⟨x, hx⟩ := ha i
    obtain ⟨y, hy⟩ := hb i
    exact ⟨x + y, by rw [LinearMap.add_apply, hx, hy, add_smul]⟩
  smul_mem' := by
    intro c a ha i
    obtain ⟨x, hx⟩ := ha i
    exact ⟨c * x, by rw [LinearMap.smul_apply, hx, smul_smul]⟩
  lie_mem' := by
    intro a b ha hb
    rw [diagonal_lie_zero B ha hb]
    exact fun i ↦ ⟨0, (zero_smul K (B i)).symm⟩

theorem mem_diagonal (a : End K V) : a ∈ diagonalLie B ↔ Diagonal B a := Iff.rfl

def proj (i : ι) : End K V := (B.coord i).smulRight (B i)

theorem proj_apply (i : ι) (v : V) : proj B i v = B.repr v i • B i := rfl

theorem proj_self (i : ι) : proj B i (B i) = B i := by
  simp [proj_apply]

theorem proj_mem (i : ι) : proj B i ∈ diagonalLie B := by
  classical
  intro j
  by_cases h : j = i
  · subst j
    exact ⟨1, by rw [proj_self, one_smul]⟩
  · exact ⟨0, by simp [proj_apply, B.repr_self_apply, h]⟩

theorem diagonal_of_normalizing
    (h : ∀ b ∈ diagonalLie B, ⁅a, b⁆ ∈ diagonalLie B) : Diagonal B a := by
  intro i
  obtain ⟨c, hc⟩ := (mem_diagonal B _).mp (h _ (proj_mem B i)) i
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, proj_self,
    proj_apply] at hc
  exact ⟨c + B.repr (a (B i)) i, by rw [add_smul, ← hc, sub_add_cancel]⟩

theorem diagonal_abelian : IsLieAbelian (diagonalLie B) :=
  ⟨fun a b ↦ Subtype.ext (diagonal_lie_zero B a.property b.property)⟩

theorem diagonal_isCartan : (diagonalLie B).IsCartanSubalgebra where
  nilpotent := by
    letI := diagonal_abelian B
    infer_instance
  self_normalizing := le_antisymm
    (fun a ha ↦ diagonal_of_normalizing B (((diagonalLie B).mem_normalizer_iff a).mp ha))
    (diagonalLie B).le_normalizer

theorem commutes_iff (a : End K V) :
    (∀ b ∈ diagonalLie B, Commute a b) ↔ Diagonal B a := by
  constructor
  · intro h
    apply diagonal_of_normalizing B
    intro b hb
    rw [Ring.lie_def, (h b hb).eq, sub_self]
    exact (diagonalLie B).zero_mem
  · exact fun ha _ hb ↦ diagonal_commute B ha hb

end BMSZ.Counting.Symmetric.Marked.Cartan
