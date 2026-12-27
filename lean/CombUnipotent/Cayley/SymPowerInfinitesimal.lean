import CombUnipotent.Cayley.SymPowerAction
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # The three vector fields on binary forms -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}

open Orbit.StringSpace

theorem H_term (j : Fin (n+1)) :
    (identify n ((triple n).H (St.monomial j))).val =
      X 0 * pderiv 0 (term j).val - X 1 * pderiv 1 (term j).val := by
  have h : (triple n).H (St.monomial j) = (twice j : ℂ) • St.monomial j := by
    rw [St.monomial,map_smul,h_bin,smul_comm]
  rw [h,map_smul,identify_term,Submodule.coe_smul]
  change _ = X 0 * pderiv 0 (MvPolynomial.monomial (powers j) 1) -
    X 1 * pderiv 1 (MvPolynomial.monomial (powers j) 1)
  rw [X_mul_pderiv_monomial,X_mul_pderiv_monomial,Binary.first,Binary.last,
    ← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ,← sub_smul]
  have eq : (twice j : ℂ) = ((n-j.val:ℕ):ℂ) - j.val := by
    rw [Nat.cast_sub (by omega),twice]
    push_cast
    ring
  rw [eq]
  rfl

theorem E_term (j : Fin (n+1)) :
    (identify n ((triple n).E (St.monomial j))).val = X 0 * pderiv 1 (term j).val := by
  change (identify n (shift n (St.monomial j))).val =
    X 0 * pderiv 1 (MvPolynomial.monomial (powers j) 1)
  rw [pderiv_monomial,Binary.last]
  cases j using Fin.cases with
  | zero => simp [St.monomial,first_zero]
  | succ i =>
    have hp : Finsupp.single 0 1 + (powers i.succ - Finsupp.single 1 1) =
        powers i.castSucc := by
      ext k
      rcases show k = 0 ∨ k = 1 by omega with rfl|rfl <;>
        simp [Finsupp.tsub_apply,Binary.first,Binary.last]
      omega
    rw [shift_monomial,map_smul,identify_term,Submodule.coe_smul,X,monomial_mul_monomial,hp]
    simp [term,smul_monomial]

theorem F_last (n : ℕ) : lowering n (bin (Fin.last n)) = 0 := by
  ext i
  cases i using Fin.cases <;> simp [bin_apply]

theorem F_term (j : Fin (n+1)) :
    (identify n ((triple n).F (St.monomial j))).val = X 1 * pderiv 0 (term j).val := by
  change (identify n (lowering n (St.monomial j))).val =
    X 1 * pderiv 0 (MvPolynomial.monomial (powers j) 1)
  rw [pderiv_monomial,Binary.first]
  cases j using Fin.lastCases with
  | last => simp [St.monomial,F_last]
  | cast i =>
    have hp : Finsupp.single 1 1 + (powers i.castSucc - Finsupp.single 0 1) =
        powers i.succ := by
      ext k
      rcases show k = 0 ∨ k = 1 by omega with rfl|rfl <;>
        simp [Finsupp.tsub_apply,Binary.first,Binary.last] <;> omega
    rw [lower_monomial,map_smul,identify_term,Submodule.coe_smul,X,monomial_mul_monomial,hp]
    simp [term,smul_monomial,Nat.cast_sub (show i.val ≤ n by omega)]

/-- For the column convention of the symmetric power, A acts by the vector field
with components equal to the two substituted linear forms. -/
def vectorField (A : Mat) : Module.End ℂ Pol :=
  (LinearMap.mulLeft ℂ (column A 0) ∘ₗ (pderiv 0).toLinearMap) +
  (LinearMap.mulLeft ℂ (column A 1) ∘ₗ (pderiv 1).toLinearMap)

theorem vectorField_apply (A : Mat) (p : Pol) :
    vectorField A p = column A 0 * pderiv 0 p + column A 1 * pderiv 1 p := rfl

theorem vectorField_X (A : Mat) (i : Fin 2) : vectorField A (X i) = column A i := by
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    simp [vectorField_apply,pderiv_X]

theorem vectorField_mul (A : Mat) (p q : Pol) :
    vectorField A (p * q) = vectorField A p * q + p * vectorField A q := by
  simp only [vectorField_apply,pderiv_mul]
  ring

private theorem rearrange (x y z w : Pol) : x - y + z + w = x + w + (z + -y) := by
  abel

theorem infinitesimal_term (m : Sl) (j : Fin (n+1)) :
    (identify n ((triple n).hom m (St.monomial j))).val = vectorField m.val (term j).val := by
  simp only [Normal.hom_apply,Normal.action,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,Submodule.coe_add,Submodule.coe_smul,H_term,E_term,F_term,
    vectorField_apply,column,Sl.diag,add_mul,smul_mul_assoc,smul_sub,neg_smul,neg_mul]
  exact rearrange _ _ _ _

theorem infinitesimal (m : Sl) (x : Std n) :
    (identify n ((triple n).hom m x)).val = vectorField m.val (identify n x).val := by
  let f := (Forms n).subtype ∘ₗ (identify n).toLinearMap
  suffices h : f ∘ₗ (triple n).hom m = vectorField m.val ∘ₗ f from LinearMap.congr_fun h x
  apply on_terms
  intro j
  change (identify n ((triple n).hom m (St.monomial j))).val =
    vectorField m.val (identify n (St.monomial j)).val
  rw [identify_term,infinitesimal_term]

end BMSZ.Cayley.St.Binary
