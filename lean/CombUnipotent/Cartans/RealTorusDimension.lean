import CombUnipotent.Cartans.RealTorusExponential
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Independent real coordinates on the diagonal Cartan algebra -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Sum Lines Complex
variable {t s r : ℕ} {A : Type}

abbrev Parameters (t s r : ℕ) (A : Type) :=
  (Fin t → ℂ) × ((Fin s ⊕ Fin r) → ℝ) × (A → ℝ)

def coordinate (z : Parameters t s r A) : Axes t s r A → ℂ
  | inl (i,false) => z.1 i
  | inl (i,true) => -conj (z.1 i)
  | inr (inl i) => (z.2.1 i : ℂ) * I
  | inr (inr a) => z.2.2 a

def parameters (t s r : ℕ) (A : Type) :
    Parameters t s r A ≃ₗ[ℝ] Tangent t s r A where
  toFun z := ⟨coordinate z,by
    refine ⟨fun i ↦ rfl, fun i ↦ ?_, fun a ↦ ?_⟩ <;> simp [coordinate]⟩
  invFun v := (fun i ↦ v.val (inl (i,false)),
    fun i ↦ (v.val (inr (inl i))).im,fun a ↦ (v.val (inr (inr a))).re)
  left_inv z := by
    simp [coordinate]
  right_inv v := by
    apply Subtype.ext
    funext j
    rcases j with ⟨i,_|_⟩|(k|a)
    · rfl
    · exact (v.property.1 i).symm
    · have he := congrArg Complex.re (v.property.2.1 k)
      simp only [neg_re,conj_re] at he
      apply Complex.ext <;> simp [coordinate]
      linarith
    · have he := congrArg Complex.im (v.property.2.2 a)
      simp only [conj_im] at he
      apply Complex.ext <;> simp [coordinate]
      linarith
  map_add' z w := by
    apply Subtype.ext
    funext j
    rcases j with ⟨i,_|_⟩|(k|a) <;> simp [coordinate,add_mul,add_comm]
  map_smul' c z := by
    apply Subtype.ext
    funext j
    rcases j with ⟨i,_|_⟩|(k|a) <;> simp [coordinate,Algebra.smul_def,mul_assoc]

theorem tangent_rank (t s r : ℕ) (A : Type) [Fintype A] :
    finrank ℝ (Tangent t s r A) = 2*t + s + r + Fintype.card A := by
  rw [← (parameters t s r A).finrank_eq]
  simp [Parameters,finrank_prod,finrank_pi_fintype,finrank_real_complex]
  omega

end BMSZ.Counting.RealTorus
