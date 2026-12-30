import CombUnipotent.AC.QuadraticStep
import CombUnipotent.AC.PBWImageCharacter

/-! # One PBW representative for both polynomial evaluations in IT2a -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Polynomial Saturation Saturation.Rees Theory.MixedBound
open scoped Classical

variable {R A D : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]
  [Ring D] [Algebra ℂ D] (B : Filtered R) (φ : R →ₐ[ℂ] A)
  (F : ℕ → Submodule ℂ D) [SetLike.GradedMonoid F] (h : Monotone F)
  (comm : ∀ x y : Reduction F h, x * y = y * x)
  (ψ : R →ₗ[ℂ] D) (degree : ∀ x ∈ B.V, ψ x ∈ F 2)

/-- The commutative ring has the operations of the actual Rees quotient. -/
@[instance_reducible] def commutativeReduction : CommRing (Reduction F h) :=
  { (inferInstance : Ring _) with mul_comm := comm }

/-- The degree-two symbol on the entire PBW generating space. -/
def secondSymbol : B.V →ₗ[ℂ] Reduction F h :=
  (symbol F h 2).comp ((ψ.comp B.V.subtype).codRestrict _ fun x ↦ degree _ x.prop)

theorem secondSymbol_apply (x : B.V) :
    secondSymbol B F h ψ degree x = symbol F h 2 ⟨ψ x.val,degree _ x.prop⟩ := rfl

variable (unital : ψ 1 = 1)
  (prod : (∀ a b, ψ (a*b) = ψ a * ψ b) ∨ (∀ a b, ψ (a*b) = ψ b * ψ a))
  {ι : Type} (e : ι → B.V)

include unital prod in
/-- The same word polynomial lifts each side. The quotient map need not
be injective, even on the scalar line. -/
theorem simultaneous_representatives (p : MvPolynomial ι ℂ) :
    letI := PBWImage.commRing B φ
    letI := commutativeReduction F h comm
    ∃ (a : ring (words B.V)) (r : PBWImage.FilteredRing B φ) (b : ring F),
      PBWImage.reduce B φ r = MvPolynomial.aeval (PBWImage.principal B φ ∘ e) p ∧
      quotient F h b = MvPolynomial.aeval (secondSymbol B F h ψ degree ∘ e) p ∧
      (∀ i, r.val.coeff i = φ (a.val.coeff i)) ∧
      (∀ i, b.val.coeff (2*i) = ψ (a.val.coeff i)) ∧
      ∀ i, b.val.coeff (2*i+1) = 0 := by
  let _ := PBWImage.commRing B φ
  let _ := commutativeReduction F h comm
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c • 1,c • 1,c • 1,?_,?_,?_,?_,?_⟩
    · rw [map_smul,map_one,show MvPolynomial.C c = algebraMap ℂ (MvPolynomial ι ℂ) c from
        rfl,AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    · rw [map_smul,map_one,show MvPolynomial.C c = algebraMap ℂ (MvPolynomial ι ℂ) c from
        rfl,AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    · intro i
      change (c • (1 : Polynomial A)).coeff i = φ ((c • (1 : Polynomial R)).coeff i)
      rw [AddMonoidAlgebra.coeff_smul_apply,AddMonoidAlgebra.coeff_smul_apply,coeff_one,coeff_one,map_smul]
      split <;> simp only [map_one,map_zero]
    · intro i
      change (c • (1 : Polynomial D)).coeff (2*i) = ψ ((c • (1 : Polynomial R)).coeff i)
      rw [AddMonoidAlgebra.coeff_smul_apply,AddMonoidAlgebra.coeff_smul_apply,coeff_one,coeff_one,map_smul]
      cases i <;> simp [unital]
    · intro i
      change (c • (1 : Polynomial D)).coeff (2*i+1) = 0
      rw [AddMonoidAlgebra.coeff_smul_apply,coeff_one,ite_eq_right (by omega),smul_zero]
  | add p q hp hq =>
    obtain ⟨a,r,b,hr,hb,er,eb,ez⟩ := hp
    obtain ⟨a',r',b',hr',hb',er',eb',ez'⟩ := hq
    refine ⟨a+a',r+r',b+b',by rw [map_add,hr,hr',map_add],
      by rw [map_add,hb,hb',map_add],?_,?_,?_⟩
    · intro i
      rw [Subalgebra.coe_add,Subalgebra.coe_add,coeff_add,coeff_add,er,er',map_add]
    · intro i
      rw [Subalgebra.coe_add,Subalgebra.coe_add,coeff_add,coeff_add,eb,eb',map_add]
    · intro i
      rw [Subalgebra.coe_add,coeff_add,ez,ez',add_zero]
  | mul_X p i hp =>
    obtain ⟨a,r,b,hr,hb,er,eb,ez⟩ := hp
    obtain ⟨b',hb',eb',ez'⟩ :=
      quadratic_step F h comm ψ prod _ (degree _ (e i).prop) a.val b eb ez
    refine ⟨a * letter B.V (e i),r * PBWImage.generator B φ (e i),b',?_,?_,?_,eb',ez'⟩
    · rw [map_mul,hr,map_mul,MvPolynomial.aeval_X]
      rfl
    · rw [hb',hb,map_mul,MvPolynomial.aeval_X]
      rfl
    · intro j
      change (r.val * monomial 1 (φ (e i).val)).coeff j =
        φ ((a.val * monomial 1 (e i).val).coeff j)
      cases j with
      | zero =>
        rw [mul_coeff_zero,mul_coeff_zero,coeff_monomial_of_ne _ (by decide : 0 ≠ 1),
          coeff_monomial_of_ne _ (by decide : 0 ≠ 1),mul_zero,mul_zero,map_zero]
      | succ j => rw [coeff_mul_monomial,coeff_mul_monomial,er,map_mul]

end BMSZ.AC.IdealTransfer
