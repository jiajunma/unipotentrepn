import CombUnipotent.CountingProof.CompactAction

/-! # A compact rotation switching the two sheets

Rotate one positive axis by a full turn. The negative axis rotates by
its complex conjugate. The determinant square root makes a half turn,
giving a path from the identity to the central sign in positive rank.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {n : ℕ}

def halfTurn (t : ℝ) : ℂ := Complex.exp (t * Real.pi * Complex.I)

theorem halfTurn_cont : Continuous halfTurn := by
  unfold halfTurn
  fun_prop

theorem halfTurn_zero : halfTurn 0 = 1 := by simp [halfTurn]

theorem halfTurn_one : halfTurn 1 = -1 := by simp [halfTurn, Complex.exp_pi_mul_I]

theorem halfTurn_unitary (t : ℝ) : halfTurn t ∈ unitary ℂ := by
  have e : star (halfTurn t) = (halfTurn t)⁻¹ := by
    change conj (halfTurn t) = _
    rw [halfTurn, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  have h : halfTurn t ≠ 0 := Complex.exp_ne_zero _
  rw [Unitary.mem_iff, e]
  exact ⟨inv_mul_cancel₀ h, mul_inv_cancel₀ h⟩

def rotation (i : Fin n) (t : ℝ) : CompactMatrix n :=
  ⟨Matrix.diagonal (fun j ↦ if j = i then halfTurn t ^ 2 else 1), by
    apply Matrix.diagonal_mem_unitary.mpr
    apply Pi.mem_unitary_iff.mpr
    intro j
    split
    · exact (unitary ℂ).pow_mem (halfTurn_unitary _) 2
    · exact (unitary ℂ).one_mem⟩

theorem rotation_cont (i : Fin n) : Continuous (rotation i) := by
  have h : Continuous fun t ↦ fun j : Fin n ↦ if j = i then halfTurn t ^ 2 else 1 := by
    apply continuous_pi
    intro j
    by_cases e : j = i
    · simp only [ite_eq_left e]
      exact halfTurn_cont.pow 2
    · simp only [ite_eq_right e]
      exact continuous_const
  exact h.matrix_diagonal.subtype_mk fun t ↦ (rotation i t).property

theorem rotation_det (i : Fin n) (t : ℝ) : (rotation i t).val.det = halfTurn t ^ 2 := by
  simp [rotation, Matrix.det_diagonal]

theorem rotation_end (i : Fin n) (t : ℝ) (h : halfTurn t ^ 2 = 1) : rotation i t = 1 := by
  apply Subtype.ext
  change Matrix.diagonal _ = (1 : Matrix (Fin n) (Fin n) ℂ)
  simp [h]

def signPath (i : Fin n) (t : ℝ) : Mp n :=
  ⟨compactAction n (rotation i t), halfTurn t, by rw [compact_base, rotation_det]⟩

theorem signPath_cont (i : Fin n) : Continuous (signPath i) :=
  half_cont ((compact_cont n).comp (rotation_cont i)) halfTurn_cont

theorem signPath_zero (i : Fin n) : signPath i 0 = 1 := by
  refine half_ext ?_ halfTurn_zero
  change compactAction _ (rotation i 0) = 1
  rw [rotation_end i 0 (by rw [halfTurn_zero, one_pow]), map_one]

theorem signPath_one (i : Fin n) : signPath i 1 = centralSign (symp n) := by
  refine half_ext ?_ halfTurn_one
  change compactAction _ (rotation i 1) = 1
  rw [rotation_end i 1 (by rw [halfTurn_one]; norm_num), map_one]

end BMSZ.Counting.Metaplectic
