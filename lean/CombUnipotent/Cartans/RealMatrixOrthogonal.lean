import CombUnipotent.Cartans.RealMatrixGroup
import CombUnipotent.Cartans.RealMatrixConjugation

/-! # Agreement with the real isometry group, on even and odd axes -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus
attribute [local instance] oddDecidable

variable {t s r : ℕ} {A : Type} [DecidableEq A]

theorem paired_gram : (paired t s r A).gram = gram _ := rfl

theorem paired_conj : (paired t s r A).conjugation = J t s r A := by
  ext i j
  rw [J,matrix_apply]
  rfl

theorem odd_gram (positive : Bool) :
    (odd t s r A positive).gram = augment (gram _) (if positive then 1 else -1) := by
  ext (i|i) (j|j) <;>
    simp [FormData.gram,odd,FormData.adjoin,paired,augment,gram]

theorem odd_conj (positive : Bool) :
    (odd t s r A positive).conjugation = augment (J t s r A) 1 := by
  rw [← paired_conj]
  ext (i|i) (j|j) <;>
    simp [FormData.conjugation,odd,FormData.adjoin,augment]

variable [Fintype A]

theorem paired_group (M : Matrix (LinesOf t s r A) (LinesOf t s r A) ℂ) :
    SpecialReal M ↔
      ∃ h : M.det = 1, FormData.action M h ∈ (paired t s r A).space.realGroup := by
  simp only [FormData.real_group,paired_gram,paired_conj,SpecialReal,Compatible]
  exact ⟨fun h ↦ ⟨h.2.1,h.1,h.2.2⟩,fun ⟨hd,hm,hc⟩ ↦ ⟨hm,hd,hc⟩⟩

theorem odd_group (positive : Bool) (M : Odd (LinesOf t s r A)) :
    special (if positive then 1 else -1) M ↔
      ∃ h : M.det = 1, FormData.action M h ∈ (odd t s r A positive).space.realGroup := by
  simp only [FormData.real_group,odd_gram,odd_conj,special]
  exact ⟨fun h ↦ ⟨h.2.1,h.1,h.2.2⟩,fun ⟨hd,hm,hc⟩ ↦ ⟨hm,hd,hc⟩⟩

open CartanB.Langlands

theorem real_conjugacy (positive : Bool) {B G : Type} {e : B ⊕ G ≃ Axis t s r A}
    {d : ChoiceOfRoots t s r A} (hd : Covariant d) (x y : Parameter e d) :
    point y = point x ↔
    ∃ (M : Odd (LinesOf t s r A)) (h : M.det = 1),
      FormData.action M h ∈ (odd t s r A positive).space.realGroup ∧
      normalizes M ∧ transports M x.chart y.chart ∧
      ∀ ν u v, intertwines M u v → y.family.atWeight ν u = x.family.atWeight ν v := by
  rw [matrix_conjugacy (if positive then 1 else -1) hd,related]
  simp only [odd_group,exists_and_right]

end BMSZ.Counting.RealMatrix
