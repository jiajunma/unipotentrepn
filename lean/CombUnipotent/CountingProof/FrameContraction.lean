import CombUnipotent.CountingProof.PositiveFrame
import CombUnipotent.CountingProof.UnitaryTopology

/-! # Contracting the negative part of a positive frame

Multiplying the negative rows by a real number in the unit interval
does not affect the upper matrix. Each path starts at a change of basis
of the standard frame, with the same normalization of the determinant.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

def shrinkMatrix (t : I) (X : Rect s) : Rect s :=
  Matrix.of (Sum.elim (upper X) ((t.val : ℂ) • lower X))

theorem shrink_positive (t : I) (X : Frame s) : Positive (shrinkMatrix t X.val) := by
  rw [positive_iff]
  intro v hv
  refine lt_of_le_of_lt ?_ ((positive_iff _).mp X.property v hv)
  change (∑ i, Complex.normSq ((((t.val : ℂ) • lower X.val) *ᵥ v) i)) ≤ _
  rw [smul_mulVec]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  refine mul_le_of_le_one_left (Complex.normSq_nonneg _) ?_
  have ht := mul_le_mul_of_nonneg_left t.property.2 t.property.1
  simpa [Complex.normSq_apply] using ht.trans (by simpa using t.property.2 : t.val * 1 ≤ 1)

def shrink (t : I) (X : Frame s) : Frame s := ⟨_, shrink_positive t X⟩

theorem shrink_zero (X : Frame s) :
    shrink 0 X = reframe (origin s) (upper_invertible X).unit := by
  apply Subtype.ext
  change shrinkMatrix 0 X.val = pad 1 * (upper_invertible X).unit.val
  rw [IsUnit.unit_spec, pad_mul, one_mul]
  simp [shrinkMatrix, pad]
  rfl

theorem shrink_one (X : Frame s) : shrink 1 X = X := by
  apply Subtype.ext
  ext i j
  cases i with
  | inl i => rfl
  | inr i =>
    change ((1 : ℂ) * X.val (.inr i) j) = _
    rw [one_mul]

theorem shrink_reframe (t : I) (X : Frame s) (A : (Square s)ˣ) :
    shrink t (reframe X A) = reframe (shrink t X) A := by
  apply Subtype.ext
  ext i j
  cases i
  · rfl
  · rename_i i
    change ((t.val : ℂ) • (lower X.val * A.val)) i j =
      (((t.val : ℂ) • lower X.val) * A.val) i j
    rw [Matrix.smul_mul]

theorem shrink_origin (t : I) (s : GroupLabel) : shrink t (origin s) = origin s := by
  apply Subtype.ext
  change shrinkMatrix t (pad (1 : Square s)) = _
  rw [shrinkMatrix, upper_pad, lower_pad, smul_zero]
  rfl

theorem shrink_cont {E : Type*} [TopologicalSpace E] {t : E → I} {X : E → Frame s}
    (ht : Continuous t) (hx : Continuous X) : Continuous fun u ↦ shrink (t u) (X u) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  rintro (i | i) j
  · exact (continuous_subtypeVal.comp hx).matrix_elem _ _
  · exact (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp ht)).mul
      ((continuous_subtypeVal.comp hx).matrix_elem _ _)

theorem move_cont {E : Type*} [TopologicalSpace E] {g : E → group s} {X : E → Frame s}
    (hg : Continuous g) (hx : Continuous X) : Continuous fun u ↦ move (g u) (X u) :=
  (((projection_cont s).comp hg).matrix_mul (continuous_subtypeVal.comp hx)).subtype_mk _

end BMSZ.Counting.Metaplectic
