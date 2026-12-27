import CombUnipotent.Cayley.Invariant
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The degree n binary forms as a model of St_(n+1) in Construction §9.1 -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}


abbrev Pol := MvPolynomial (Fin 2) ℂ

abbrev Forms (n : ℕ) := homogeneousSubmodule (Fin 2) ℂ n

def powers (j : Fin (n+1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - j.val) + Finsupp.single 1 j.val

theorem first (j : Fin (n+1)) : powers j 0 = n - j.val := by
  simp [powers]

theorem last (j : Fin (n+1)) : powers j 1 = j.val := by
  simp [powers]

theorem degree (j : Fin (n+1)) : (powers j).degree = n := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two,first,last]
  omega

theorem injective : Function.Injective (powers (n := n)) := by
  intro i j h
  apply Fin.ext
  rw [← last i,← last j,h]

theorem exhaustive (u : Fin 2 →₀ ℕ) (hu : u.degree = n) : ∃ j : Fin (n+1), powers j = u := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two] at hu
  refine ⟨⟨u 1,by omega⟩,Finsupp.ext fun i ↦ ?_⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rw [first]
    dsimp only
    omega
  · exact last _

def term (j : Fin (n+1)) : Forms n :=
  ⟨MvPolynomial.monomial (powers j) 1,
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ (degree j))⟩

theorem term_eq (j : Fin (n+1)) : (term j).val = X 0 ^ (n-j.val) * X 1 ^ j.val := by
  rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,one_mul]
  rfl

def read (n : ℕ) : Forms n →ₗ[ℂ] Std n where
  toFun f j := (j.val.factorial : ℂ) * f.val.coeff (powers j)
  map_add' _ _ := by
    ext j
    simp only [Submodule.coe_add,AddMonoidAlgebra.coeff_add,_root_.add_apply,mul_add,Pi.add_apply]
  map_smul' _ _ := by
    ext j
    simp only [Submodule.coe_smul,AddMonoidAlgebra.coeff_smul,_root_.smul_apply,
      smul_eq_mul,Pi.smul_apply,RingHom.id_apply,mul_left_comm]

theorem read_term (j : Fin (n+1)) : read n (term j) = St.monomial j := by
  ext i
  change (i.val.factorial : ℂ) *
      (MvPolynomial.monomial (powers j) (1:ℂ)).coeff (powers i) =
    (j.val.factorial : ℂ) * bin j i
  simp only [coeff_monomial,injective.eq_iff,bin_apply]
  split
  · next h => rw [h]
  · rw [mul_zero,mul_zero]

theorem read_injective (n : ℕ) : Function.Injective (read n) := by
  intro f g h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro u
  by_cases hu : u.degree = n
  · obtain ⟨j,rfl⟩ := exhaustive u hu
    exact mul_left_cancel₀ (show (j.val.factorial : ℂ) ≠ 0 by
      exact_mod_cast Nat.factorial_ne_zero _) (congrFun h j)
  rw [((mem_homogeneousSubmodule _ _).mp f.prop).coeff_eq_zero hu,
    ((mem_homogeneousSubmodule _ _).mp g.prop).coeff_eq_zero hu]

theorem divided (j : Fin (n+1)) : (j.val.factorial : ℂ)⁻¹ • St.monomial j = bin j := by
  have h : (j.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [St.monomial,inv_smul_smul₀ h]

theorem read_surjective (n : ℕ) : Function.Surjective (read n) := by
  intro x
  refine ⟨∑ j, x j • ((j.val.factorial : ℂ)⁻¹ • term j),?_⟩
  simp only [map_sum,map_smul,read_term,divided,expand]

/-- The j-th basis vector of a string gives the divided monomial X^(n-j) Y^j / j!. -/
def identify (n : ℕ) : Std n ≃ₗ[ℂ] Forms n :=
  (LinearEquiv.ofBijective (read n) ⟨read_injective n,read_surjective n⟩).symm

theorem identify_term (j : Fin (n+1)) : identify n (St.monomial j) = term j :=
  (identify n).eq_symm_apply.mp (read_term j).symm


theorem identify_bin (j : Fin (n+1)) :
    identify n (bin j) = (j.val.factorial : ℂ)⁻¹ • term j := by
  rw [← divided,map_smul,identify_term]

theorem identify_coeff (x : Std n) (j : Fin (n+1)) :
    (identify n x).val.coeff (powers j) = (j.val.factorial : ℂ)⁻¹ * x j := by
  have h : (j.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have he : read n (identify n x) = x := (identify n).symm_apply_apply _
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel_left₀ h]
  exact congrFun he j

theorem on_terms {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f g : Std n →ₗ[ℂ] W} (h : ∀ j, f (St.monomial j) = g (St.monomial j)) :
    f = g := by
  apply LinearMap.ext
  intro x
  rw [← expand x]
  simp only [map_sum,map_smul,← divided,h]

end BMSZ.Cayley.St.Binary
