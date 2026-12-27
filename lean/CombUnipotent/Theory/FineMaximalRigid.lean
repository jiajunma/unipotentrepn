import CombUnipotent.Theory.FineMaximalGram

/-! # Maximality of the standard orthogonal action by reflections and permutations -/

noncomputable section

namespace BMSZ.Theory.FineMaximal
open MeasureTheory Matrix
open scoped Classical Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Matrices invariant under the real orthogonal congruence action. -/
def Invariant (B : Matrix I I ℝ) : Prop :=
  ∀ U : Matrix I I ℝ, U ∈ orthogonalGroup I ℝ → U * B * Uᵀ = B

namespace Invariant
variable {B : Matrix I I ℝ} (h : Invariant B)
include h

theorem off {i j : I} (hne : i ≠ j) : B i j = 0 := by
  let d : I → ℝ := fun k ↦ if i = k then -1 else 1
  let U := Matrix.diagonal d
  have hu : U ∈ orthogonalGroup I ℝ := by
    rw [mem_orthogonalGroup_iff,show U = Matrix.diagonal d from rfl,diagonal_transpose,
      diagonal_mul_diagonal]
    have hd : (fun i ↦ d i * d i) = fun _ ↦ 1 := by
      funext k
      by_cases hk : i = k <;> simp [d,hk]
    rw [hd,diagonal_one]
  have he : (U * B * Uᵀ) i j = B i j := congrArg (fun M ↦ M i j) (h U hu)
  rw [show U = Matrix.diagonal d from rfl,diagonal_transpose,Matrix.mul_diagonal,
    Matrix.diagonal_mul] at he
  simp [d,hne] at he
  linarith

theorem diagonal (i j : I) : B i i = B j j := by
  let σ := Equiv.swap i j
  let U : Matrix I I ℝ := .of fun r s ↦ if σ r = s then 1 else 0
  have hu : U ∈ orthogonalGroup I ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext r s
    simp [U,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  have he : (U * B * Uᵀ) i i = B i i := congrArg (fun M ↦ M i i) (h U hu)
  simpa [U,σ,Matrix.mul_apply] using he.symm

theorem scalar (i : I) : B = B i i • (1 : Matrix I I ℝ) := by
  ext j k
  by_cases he : j = k
  · subst k
    simpa using h.diagonal j i
  · simp [h.off he,he]

end Invariant

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (m : K →* Matrix I I ℝ)

/-- Any continuous compact matrix image containing the full orthogonal
group coincides with it. The empty coordinate set is included. -/
theorem maximal (hc : Continuous m)
    (ho : ∀ U : Matrix I I ℝ, U ∈ orthogonalGroup I ℝ → ∃ k, m k = U)
    (k : K) : m k ∈ orthogonalGroup I ℝ := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hi : Invariant (gram m) := by
    intro U hU
    obtain ⟨g,rfl⟩ := ho U hU
    exact invariant m hc g
  rw [mem_orthogonalGroup_iff]
  ext i j
  have he := invariant m hc k
  rw [hi.scalar i,Matrix.mul_smul,Matrix.smul_mul,mul_one] at he
  have hj := congrArg (fun M ↦ M i j) he
  exact mul_left_cancel₀ (positive m hc i).ne' hj

end BMSZ.Theory.FineMaximal
