import CombUnipotent.Theory.GoodIntegralOscillatorPfNormalized
import Mathlib.LinearAlgebra.Determinant

/-! # Multilinearity before Pfaffian alternation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate Matrix
namespace OscillatorChoice.Rallis.Fischer
namespace Skew.Pf

variable {n : ℕ}
abbrev Vectors (n : ℕ) := Point (Fin n) → ℂ
abbrev Square (n : ℕ) := Matrix (Point (Fin n)) (Point (Fin n)) ℂ

variable (Z : Square n)

def bilinear (v : Point (Fin n) → Vectors n) (i : Fin n) :=
  v (i,false) ⬝ᵥ Z *ᵥ v (i,true)

def product (v : Point (Fin n) → Vectors n) :=
  ∏ i, bilinear Z v i

theorem single_update (v : Point (Fin n) → Vectors n) (i : Fin n) (b : Bool)
    (x : Vectors n) : product Z (Function.update v (i,b) x) =
    bilinear Z (Function.update v (i,b) x) i *
      ∏ j ∈ Finset.univ.erase i, bilinear Z v j := by
  rw [product,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have he := (Finset.mem_erase.mp hj).1
  simp [bilinear,he]

def multi : (Point (Fin n) → Vectors n) →ₘₗ[ℂ] ℂ := MultilinearMap.mk' (product Z)
  (by
    rintro v ⟨i,b⟩ x y
    rw [single_update,single_update,single_update,← add_mul]
    cases b <;> simp [bilinear,add_dotProduct,Matrix.mulVec_add,
      dotProduct_add])
  (by
    rintro v ⟨i,b⟩ c x
    rw [single_update,single_update,← smul_mul_assoc]
    cases b <;> simp [bilinear,smul_dotProduct,Matrix.mulVec_smul,
      dotProduct_smul])

def volume : Vectors n [⋀^Point (Fin n)]→ₗ[ℂ] ℂ :=
  MultilinearMap.alternatization (multi Z)

end Skew.Pf
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
