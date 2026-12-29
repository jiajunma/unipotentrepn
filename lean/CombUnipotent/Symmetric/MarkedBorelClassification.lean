import CombUnipotent.Symmetric.MarkedBorelTriangular
import CombUnipotent.Symmetric.MarkedBorelSupport
import Mathlib.Data.Fin.Tuple.Sort

/-! # Borel subalgebras containing a diagonal Cartan subalgebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (a : Equiv.Perm (Fin n))

theorem derived_le_height (r : ℕ) : derivedSeries K (triangular B a) r ≤ height B a r := by
  induction r with
  | zero => exact fun f _ ↦ f.property
  | succ r ih =>
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_le_iff]
    intro f hf g hg
    exact Above.lie_succ ((mem_height B a _ _).mp (ih hf)) ((mem_height B a _ _).mp (ih hg))

theorem height_eq_bot : height B a n = ⊥ := by
  apply le_bot_iff.mp
  intro f hf
  rw [LieSubmodule.mem_bot]
  apply Subtype.ext
  apply entry_ext B
  intro i j
  rw [show (0 : triangular B a).val = 0 from rfl, entry_zero]
  exact (mem_height B a n f).mp hf i j (by omega)

theorem triangular_solvable : IsSolvable (triangular B a) :=
  IsSolvable.mk (le_bot_iff.mp ((derived_le_height B a n).trans_eq (height_eq_bot B a)))

theorem diagonal_le : diagonalLie B ≤ triangular B a := by
  intro f hf i j h
  obtain ⟨c, hc⟩ := (mem_diagonal B _).mp hf j
  have hij : i ≠ j := by rintro rfl; omega
  simp [entry, hc, hij]

theorem unit_mem_iff (i j : Fin n) : matrixUnit B i j ∈ triangular B a ↔ a i ≤ a j := by
  constructor
  · intro hm
    by_contra! ht
    have e := (mem_triangular B a _).mp hm i j ht
    simp [matrixUnit_entry] at e
  · intro h k l hl
    rw [matrixUnit_entry]
    split
    · obtain ⟨rfl, rfl⟩ := ‹k = i ∧ l = j›
      exact False.elim (not_lt_of_ge h hl)
    · rfl

theorem triangular_inclusion {b : Equiv.Perm (Fin n)}
    (h : triangular B a ≤ triangular B b) : a = b := by
  have hm : Monotone (b * a⁻¹) := by
    intro i j hij
    exact (unit_mem_iff B b _ _).mp (h ((unit_mem_iff B a (a.symm i) (a.symm j)).mpr
      (by rw [a.apply_symm_apply, a.apply_symm_apply]; exact hij)))
  exact (mul_inv_eq_one.mp ((Equiv.Perm.monotone_iff _).mp hm)).symm

def IsBorel {L : Type*} [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L) : Prop :=
  IsSolvable H ∧ ∀ D : LieSubalgebra K L, IsSolvable D → H ≤ D → D ≤ H

variable [CharZero K] (H : LieSubalgebra K (End K V))

theorem le_triangular (hd : diagonalLie B ≤ H) (hs : IsSolvable H) :
    ∃ b : Equiv.Perm (Fin n), H ≤ triangular B b := by
  obtain ⟨b, hb⟩ := support_order B H hd hs
  refine ⟨b, fun f hf ↦ (mem_triangular B b f).mpr ?_⟩
  intro i j h
  by_contra e
  exact (not_lt_of_ge (hb i j (extract_unit B hd hf e))) h

theorem triangular_borel : IsBorel (triangular B a) := by
  refine ⟨triangular_solvable B a, ?_⟩
  intro D hs hd
  obtain ⟨b, hb⟩ := le_triangular B D ((diagonal_le B a).trans hd) hs
  rwa [triangular_inclusion B a (hd.trans hb)]

theorem borel_iff : diagonalLie B ≤ H ∧ IsBorel H ↔
    ∃! a : Equiv.Perm (Fin n), H = triangular B a := by
  constructor
  · rintro ⟨hd, hs, hm⟩
    obtain ⟨a, ha⟩ := le_triangular B H hd hs
    have he := le_antisymm ha (hm _ (triangular_solvable B a) ha)
    refine ⟨a, he, fun b hb ↦ triangular_inclusion B b ?_⟩
    exact (hb.symm.trans he).le
  · rintro ⟨a, rfl, _⟩
    exact ⟨diagonal_le B a, triangular_borel B a⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
