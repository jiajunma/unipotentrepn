import CombUnipotent.Cartans.RealMatrixSpRoot

/-! # Cartan involution on an imaginary root generator -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard.Data
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData LinearMap.BilinForm
variable {I : Type} (D : Data I) [Fintype I]

variable [DecidableEq I]

theorem fixed_lines {i j : I} {a b : ℂ}
    (hi : D.L (letter i) = a • letter i) (hj : D.L (letter j) = b • letter j) :
    D.space.theta (D.generator i j) = (a*b) • D.generator i j := by
  rw [generator,tensor_theta,hi,hj,tensor_smul]

theorem exchange {i j : I} {a b : ℂ}
    (hi : D.L (letter i) = a • letter j) (hj : D.L (letter j) = b • letter i) :
    D.space.theta (D.generator i j) = (-D.ε*D.d) • D.generator i j := by
  have hab : a * b = D.d := by
    have he := D.L_sq (letter i)
    rw [hi,map_smul,hj,smul_smul] at he
    simpa [letter_apply] using congrFun he i
  rw [generator,tensor_theta,hi,hj,tensor_smul,tensor_flip,smul_smul,hab,mul_comm]

theorem grade {i j : I} {u : Prop} [Decidable u] (hne : i ≠ j ∨ D.ε = -1)
    (h : D.space.theta (D.generator i j) = (if u then (1:ℂ) else -1) • D.generator i j) :
    (D.generator i j ∈ D.space.k ↔ u) ∧ (D.generator i j ∈ D.space.p ↔ ¬u) := by
  by_cases hu : u
  · have hk : D.generator i j ∈ D.space.k := by rw [compact_iff,h,ite_eq_left hu,one_smul]
    exact ⟨iff_of_true hk hu,iff_of_false (D.classify hne hk) (not_not.mpr hu)⟩
  · have hp : D.generator i j ∈ D.space.p := by
      rw [noncompact_iff,h,ite_eq_right hu]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.smul_apply,LinearMap.neg_apply,neg_smul,one_smul]
    have hn : D.generator i j ∉ D.space.k := fun h' ↦ D.classify hne h' hp
    simp [hn,hu,hp]

end BMSZ.Counting.RealMatrix.Standard.Data
