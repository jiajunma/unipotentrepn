import CombUnipotent.Cartans.RealMatrixOrientationSign

/-! # The determinant test for linear transformations of the standard classical space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Matrix FormData Change Lines
open CartanB.Langlands (N)
variable {t s r a : ℕ} {A : Type}

variable [DecidableEq A] [Fintype A]
abbrev Linear (t s r : ℕ) (A : Type) :=
  Vec (LinesOf t s r A) ≃ₗ[ℂ] Vec (LinesOf t s r A)

theorem linear_orthogonal (g : Linear t s r A) :
    g ∈ (paired t s r A).space.realGroup ↔ orthogonal (matrixOf g) := by
  let D := paired t s r A
  have h := and_congr (D.preserves (matrixOf g)) (D.conjugates (matrixOf g))
  simp only [matrixOf_apply,D,paired_gram,paired_conj] at h
  exact h

theorem linear_exists {M : Mat t s r A} (ho : orthogonal M) :
    ∃ g : Linear t s r A, matrixOf g = M := by
  have hu := (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (det_sq ho.1)))
  have hi : Function.Injective M.vecMulLinear := Matrix.vecMul_injective_iff_isUnit.mpr hu
  let g : Linear t s r A :=
    LinearEquiv.ofBijective M.vecMulLinear ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨g,Matrix.vecMul_injective ?_⟩
  funext x
  exact matrixOf_apply g x

theorem linear_normalizer (g : Linear t s r A) :
    across g (torus t s r A) (torus t s r A) ↔ Normalizes (matrixOf g) := by
  unfold across Normalizes
  rw [and_comm]
  simp only [FormData.intertwines_iff]
  exact and_congr (forall_congr' fun z ↦ forall_congr' fun _ ↦ exists_congr fun w ↦
    and_congr Iff.rfl (forall_congr' fun _ ↦ eq_comm))
    (forall_congr' fun z ↦ forall_congr' fun _ ↦ exists_congr fun w ↦
    and_congr Iff.rfl (forall_congr' fun _ ↦ eq_comm))

theorem negative_linear (t s r a : ℕ) :
    (∃ g : Linear t s r (Fin a), g ∈ (paired t s r (Fin a)).space.realGroup ∧
      across g (torus t s r (Fin a)) (torus t s r (Fin a)) ∧ LinearMap.det g.toLinearMap = -1)
      ↔ 0 < s+r+a := by
  rw [← negative_matrix t]
  constructor
  · rintro ⟨g,hg,hc,hd⟩
    exact ⟨_,(linear_orthogonal g).mp hg,(linear_normalizer g).mp hc,(matrixOf_det g).trans hd⟩
  · rintro ⟨M,hm,hn,hd⟩
    obtain ⟨g,rfl⟩ := linear_exists hm
    exact ⟨g,(linear_orthogonal g).mpr hm,(linear_normalizer g).mpr hn,(matrixOf_det g).symm.trans hd⟩

end BMSZ.Counting.RealMatrix.TypeDModel
