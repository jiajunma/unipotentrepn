import CombUnipotent.Cartans.RealMatrixForms

/-! # Orthogonal real points in the matrix and ClassicalSpace descriptions -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.FormData
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Matrix
variable {I : Type} [DecidableEq I] [Fintype I] (D : FormData I)

def gram : Matrix I I ℂ := Matrix.of fun i k ↦ if D.partner i = k then D.b i else 0
def conjugation : Matrix I I ℂ := Matrix.of fun i k ↦ if D.real i = k then D.j i else 0

theorem B_dot (x y : Vec I) : D.B x y = x ⬝ᵥ (D.gram *ᵥ y) := by
  rw [B_apply]
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  simp [Matrix.mulVec,dotProduct,gram,ite_mul]
  ring

theorem J_row (x : Vec I) : D.J x = (conj ∘ x) ᵥ* D.conjugation := by
  funext i
  have he (k : I) : D.real k = i ↔ k = D.real i := by
    rw [← D.real.injective.eq_iff (a := k) (b := D.real i),D.real_sq]
  simp [J_apply,conjugation,Matrix.vecMul,dotProduct,he,D.j_real,mul_comm]

theorem B_change (A : Matrix I I ℂ) (x y : Vec I) :
    D.B (x ᵥ* A) (y ᵥ* A) = x ⬝ᵥ ((A * D.gram * Aᵀ) *ᵥ y) := by
  rw [B_dot,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec x A]

theorem preserves (A : Matrix I I ℂ) :
    (∀ x y, D.B (x ᵥ* A) (y ᵥ* A) = D.B x y) ↔ A * D.gram * Aᵀ = D.gram := by
  simp only [B_change]
  simp only [B_dot]
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro k
    funext i
    simpa only [single_dotProduct,one_mul] using h (Pi.single i 1) (Pi.single k 1)
  · intro h x y
    rw [h]

theorem conjugates (A : Matrix I I ℂ) :
    (∀ x, D.J (x ᵥ* A) = (D.J x) ᵥ* A) ↔
      D.conjugation * A = A.map (starRingEnd ℂ) * D.conjugation := by
  have he (x : Vec I) : conj ∘ (x ᵥ* A) = (conj ∘ x) ᵥ* A.map (starRingEnd ℂ) :=
    funext ((starRingEnd ℂ).map_vecMul A x)
  simp only [J_row,he,Matrix.vecMul_vecMul]
  constructor
  · intro h
    apply Matrix.vecMul_injective
    funext x
    have hx : conj ∘ (conj ∘ x) = x := by ext; simp
    simpa only [hx] using (h (conj ∘ x)).symm
  · intro h x
    rw [h]

def action (A : Matrix I I ℂ) (h : A.det = 1) : Vec I ≃ₗ[ℂ] Vec I :=
  by
    have hi : Function.Injective A.vecMulLinear :=
      Matrix.vecMul_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr (by rw [h]; exact isUnit_one))
    exact LinearEquiv.ofBijective A.vecMulLinear ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem action_apply (A : Matrix I I ℂ) (h : A.det = 1) (x : Vec I) :
    action A h x = x ᵥ* A := rfl

theorem real_group (A : Matrix I I ℂ) (h : A.det = 1) :
    action A h ∈ D.space.realGroup ↔
    A * D.gram * Aᵀ = D.gram ∧ D.conjugation * A = A.map (starRingEnd ℂ) * D.conjugation :=
  and_congr (D.preserves A) (D.conjugates A)

end BMSZ.Counting.RealMatrix.FormData
