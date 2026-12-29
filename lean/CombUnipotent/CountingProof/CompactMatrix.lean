import CombUnipotent.CountingProof.SymplecticTopology
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # The standard compact subgroup of the real symplectic group

A unitary matrix acts by itself on the positive summand and by its
complex conjugate on the negative summand. Both actions preserve the
form and the pair commutes with the original real structure.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {n : ℕ}

abbrev CompactMatrix (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

def compactMatrix (A : CompactMatrix n) : Sq (balanced n) :=
  fromBlocks A.val 0 0 (A.val.map conj)

theorem compactMatrix_one (n : ℕ) : compactMatrix (1 : CompactMatrix n) = 1 := by
  change fromBlocks 1 0 0 ((1 : Matrix (Fin n) (Fin n) ℂ).map conj) = _
  rw [Matrix.map_one, fromBlocks_one] <;> simp

theorem compactMatrix_mul (A B : CompactMatrix n) :
    compactMatrix (A * B) = compactMatrix A * compactMatrix B := by
  unfold compactMatrix
  rw [Submonoid.coe_mul, Matrix.map_mul, fromBlocks_multiply]
  simp

theorem compactMatrix_cont (n : ℕ) : Continuous (compactMatrix (n := n)) := by
  apply continuous_subtypeVal.matrix_fromBlocks continuous_const continuous_const
  exact continuous_matrix fun i j ↦ continuous_star.comp (continuous_subtypeVal.matrix_elem i j)

theorem split_q (v w : V (balanced n)) : Q (balanced n) v w =
    star (w ∘ Sum.inl) ⬝ᵥ (v ∘ Sum.inl) - star (w ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) := by
  simp [Q, Fintype.sum_sum_type, Covariant.sign, Finset.sum_neg_distrib, dotProduct,
    mul_comm, sub_eq_add_neg]

theorem compact_dot {A : Matrix (Fin n) (Fin n) ℂ} (h : A ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (v w : Fin n → ℂ) : star (A *ᵥ w) ⬝ᵥ (A *ᵥ v) = star w ⬝ᵥ v := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, h.1, vecMul_one]

theorem compact_pos (A : CompactMatrix n) (v : V (balanced n)) :
    (compactMatrix A *ᵥ v) ∘ Sum.inl = A.val *ᵥ (v ∘ Sum.inl) := by
  simp [compactMatrix, fromBlocks_mulVec, Function.comp_def]

theorem compact_neg (A : CompactMatrix n) (v : V (balanced n)) :
    (compactMatrix A *ᵥ v) ∘ Sum.inr = A.val.map conj *ᵥ (v ∘ Sum.inr) := by
  simp [compactMatrix, fromBlocks_mulVec, Function.comp_def]

theorem compact_unitary (A : CompactMatrix n) :
    Signature.Unitary (balanced n) (compactMatrix A) := by
  intro v w
  have ha : A.val.map conj ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Matrix.map_star_mem_unitaryGroup_iff.mpr A.property
  rw [split_q, split_q, compact_pos, compact_neg, compact_pos, compact_neg,
    compact_dot A.property, compact_dot ha]

theorem compact_exchange (A : CompactMatrix n) (x : V (balanced n)) :
    exchange n (compactMatrix A *ᵥ x) = compactMatrix A *ᵥ exchange n x := by
  funext i
  cases i <;> simp [exchange, compactMatrix, fromBlocks_mulVec, mulVec, dotProduct,
    map_sum, Function.comp_def]

theorem compact_exists (A : CompactMatrix n) :
    ∃ g : symp n, projection _ g.val = compactMatrix A := by
  obtain ⟨g, hg⟩ := lift_matrix (compact_unitary A)
  have hm : g ∈ symp n := (mem_symp _).mpr (by rw [hg]; exact compact_exchange A)
  exact ⟨⟨g, hm⟩, hg⟩

end BMSZ.Counting.Metaplectic
