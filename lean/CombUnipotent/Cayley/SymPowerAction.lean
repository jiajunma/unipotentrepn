import CombUnipotent.Cayley.SymPower
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # The symmetric power representation by substitution of the matrix columns -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}


abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev SLTwo := Matrix.SpecialLinearGroup (Fin 2) ℂ

def column (A : Mat) (i : Fin 2) : Pol := A 0 i • X 0 + A 1 i • X 1

theorem column_degree (A : Mat) (i : Fin 2) : IsHomogeneous (column A i) 1 := by
  have h (j : Fin 2) := (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℂ j)
  exact (mem_homogeneousSubmodule _ _).mp
    ((Forms 1).add_mem ((Forms 1).smul_mem _ (h 0)) ((Forms 1).smul_mem _ (h 1)))

def substitution (A : Mat) : Pol →ₐ[ℂ] Pol := aeval (column A)

theorem substitution_X (A : Mat) (i : Fin 2) :
    substitution A (X i) = column A i := aeval_X _ _

theorem substitution_one : substitution 1 = AlgHom.id ℂ Pol := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [substitution_X]
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [column]

theorem substitution_mul (A B : Mat) :
    substitution (A * B) = (substitution A).comp (substitution B) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,substitution_X,substitution_X,column,column,map_add,map_smul,map_smul,
    substitution_X,substitution_X]
  simp only [column,Matrix.mul_apply,Fin.sum_univ_two,smul_add,add_smul,smul_smul]
  simp only [mul_comm,add_left_comm,add_assoc]

theorem substitution_degree (A : Mat) (p : Forms n) : substitution A p.val ∈ Forms n := by
  apply (mem_homogeneousSubmodule _ _).mpr
  simpa only [substitution,one_mul] using ((mem_homogeneousSubmodule _ _).mp p.prop).aeval
    (column A) (column_degree A)

def action (n : ℕ) : Mat →* Module.End ℂ (Forms n) where
  toFun A := ((substitution A).toLinearMap ∘ₗ (Forms n).subtype).codRestrict _
    (substitution_degree A)
  map_one' := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change substitution 1 p.val = p.val
    rw [substitution_one];rfl
  map_mul' A B := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change substitution (A*B) p.val = substitution A (substitution B p.val)
    rw [substitution_mul];rfl

def sym (n : ℕ) : SLTwo →* Module.End ℂ (Forms n) :=
  (action n).comp Matrix.SpecialLinearGroup.coeMonoidHom

theorem action_apply (A : Mat) (p : Forms n) :
    (action n A p).val = substitution A p.val := rfl

theorem action_term (A : Mat) (j : Fin (n+1)) :
    (action n A (term j)).val = column A 0 ^ (n-j.val) * column A 1 ^ j.val := by
  rw [action_apply,term_eq,map_mul,map_pow,map_pow,substitution_X,substitution_X]

theorem sym_term (g : SLTwo) (j : Fin (n+1)) :
    (sym n g (identify n (St.monomial j))).val =
      column g.val 0 ^ (n-j.val) * column g.val 1 ^ j.val := by
  rw [identify_term]
  exact action_term _ _


/-- The element sending X to -Y and Y to X, in the convention of §9.1. -/
def turn : SLTwo := ⟨!![0,1;-1,0],by simp [Matrix.det_fin_two]⟩

theorem turn_X : column turn.val 0 = -X 1 := by simp [turn,column]
theorem turn_Y : column turn.val 1 = X 0 := by simp [turn,column]

theorem turn_term (j : Fin (n+1)) :
    sym n turn (term j) = ((-1:ℂ)^(n-j.val)) • term j.rev := by
  apply Subtype.ext
  change (action n turn.val (term j)).val = _
  rw [action_term,turn_X,turn_Y,Submodule.coe_smul,term_eq]
  have hv : j.rev.val = n-j.val := by rw [Fin.val_rev];omega
  rw [hv,show n - (n-j.val) = j.val by omega,mul_comm,
    ← neg_one_smul ℂ (X 1 : Pol),smul_pow,mul_smul_comm]

theorem cartan (x : Std n) :
    identify n ((space n).L x) = ((-1:ℂ)^(n/2)) • sym n turn (identify n x) := by
  suffices h : (identify n).toLinearMap ∘ₗ (space n).L =
      ((-1:ℂ)^(n/2)) • (sym n turn ∘ₗ (identify n).toLinearMap) from LinearMap.congr_fun h x
  apply on_terms
  intro j
  simp only [comp_apply,LinearEquiv.coe_toLinearMap,LinearMap.smul_apply,rotate_monomial,map_smul,
    identify_term,turn_term,smul_smul]

end BMSZ.Cayley.St.Binary
