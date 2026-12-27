import CombUnipotent.Cartans.RealMatrixLinear
import CombUnipotent.Cartans.RealMatrixWedge

/-! # Weights of the skew generators under actual diagonal isometries -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.FormData
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {I : Type} [DecidableEq I] [Fintype I] (D : FormData I)

def reciprocal (z : I → ℂ) := ∀ i, z i * z (D.partner i) = 1

theorem root_apply (i j : I) (x : Vec I) :
    D.root i j x = (D.b i * x (D.partner i)) • letter j - (D.b j * x (D.partner j)) • letter i := by
  rw [root,wedge_apply,B_letter,B_letter]

/-- The eigencharacter is the product of the two weight-line characters. -/
theorem root_weight {z : I → ℂ} (hz : D.reciprocal z) (i j : I) (x : Vec I) :
    scales z (D.root i j x) = (z i * z j) • D.root i j (scales z x) := by
  funext k
  simp only [root_apply,scales,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,letter_apply]
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst i j
    simp
  · subst k
    simp [hj]
    linear_combination -D.b j * x (D.partner j) * z i * hz j
  · subst k
    simp [hi]
    linear_combination -D.b i * x (D.partner i) * z j * hz i
  · simp [hi,hj]

theorem compact_of_grade {i j : I} (hi : D.grade i = i) (hj : D.grade j = j)
    (hs : D.sign i * D.sign j = 1) :
    D.root i j ∈ D.space.k := by
  rw [D.compact_iff,D.root_theta,hi,hj,hs,one_smul]

theorem noncompact_of_grade {i j : I} (hi : D.grade i = i) (hj : D.grade j = j)
    (hs : D.sign i * D.sign j = -1) :
    D.root i j ∈ D.space.p := by
  rw [D.noncompact_iff,D.root_theta,hi,hj,hs]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.smul_apply,LinearMap.neg_apply,neg_smul,one_smul]

theorem noncompact_of_swap {i j : I} (hi : D.grade i = j) :
    D.root i j ∈ D.space.p := by
  subst j
  have he : D.sign (D.grade i) = D.sign i := by rw [grade_apply,sign_partner,sign_real]
  rw [D.noncompact_iff,D.root_theta,D.grade_sq,he,D.sign_sq,one_smul]
  exact D.wedge_flip _ _

theorem classify {i j : I} (hn : i ≠ j)
    (h : D.root i j ∈ D.space.k ∨ D.root i j ∈ D.space.p) :
    (D.root i j ∈ D.space.k ↔ D.root i j ∉ D.space.p) := by
  have he : D.root i j ∈ D.space.k → D.root i j ∈ D.space.p → False := by
    intro hk hp
    exact D.root_ne hn ((Submodule.disjoint_def.mp D.space.cartan_disjoint) _ hk hp)
  exact ⟨he,fun hp ↦ h.resolve_right hp⟩

end BMSZ.Counting.RealMatrix.FormData
