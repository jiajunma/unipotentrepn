import CombUnipotent.Symmetric.MarkedWordRegular

/-! # Eigenbases of tensor words on the complex diagonal subgroup -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module _root_.BMSZ.Counting.Symmetric.Marked.Frame
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)

/-- A full general linear representation with an eigenbasis for the specified
diagonal subgroup. The weight labels here use the physical basis order. -/
structure IntegralModel where
  space : Type
  [add : AddCommGroup space]
  [mod : Module ℂ space]
  label : Type
  [indices : Fintype label]
  basis : Basis label ℂ space
  act : Representation ℂ (V ≃ₗ[ℂ] V) space
  regular : regularCoefficients act
  weights : label → Fin n → ℤ
  eigen (i : label) (z : Fin n → ℂˣ) :
    act (diag B z) (basis i) = monomial (weights i) z • basis i

attribute [instance] IntegralModel.add IntegralModel.mod IntegralModel.indices

theorem IntegralModel.finite (M : IntegralModel B) : FiniteDimensional ℂ M.space :=
  Module.Finite.of_basis M.basis

def emptyWord : IntegralModel B where
  space := ℂ
  label := Unit
  basis := Basis.singleton Unit ℂ
  act := Representation.trivial ℂ _ ℂ
  regular := fun v L ↦ trivial_coefficient (matrixAlgebra V) v L
  weights _ := 0
  eigen i z := by rw [monomial_zero, one_smul, Representation.trivial_apply]

/-- The two coordinate characters used by the standard and dual factors. -/
theorem fundamental_pair (i : Fin n) (z : Fin n → ℂˣ) :
    monomial (Pi.single i 1) z = (z i : ℂ) ∧
    monomial (Pi.single i (-1)) z = (z i : ℂ)⁻¹ := by
  have h : monomial (Pi.single i 1) z = (z i : ℂ) := by
    change (∏ j, (z j : ℂ) ^ ((Pi.single i 1 : Fin n → ℤ) j)) = (z i : ℂ)
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zpow_zero]
  refine ⟨h, ?_⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← h, ← MonoidHom.mul_apply, ← monomial_add, ← Pi.single_add, neg_add_cancel,
    Pi.single_zero, monomial_zero]

def standardWord : IntegralModel B where
  space := V
  label := Fin n
  basis := B
  act := definingAction V
  regular := defining_regular V
  weights i := Pi.single i 1
  eigen i z := by rw [defining_apply, diag_apply, (fundamental_pair i z).1]

def dualWord : IntegralModel B where
  space := Dual ℂ V
  label := Fin n
  basis := B.dualBasis
  act := (definingAction V).dual
  regular := by
    letI := Module.Finite.of_basis B
    exact dual_regular V
  weights i := Pi.single i (-1)
  eigen i z := by
    rw [(fundamental_pair i z).2]
    exact dual_diagonal B (definingAction V) defining_apply i z

variable {B}

def IntegralModel.tensor (M N : IntegralModel B) : IntegralModel B where
  space := M.space ⊗[ℂ] N.space
  label := M.label × N.label
  basis := M.basis.tensorProduct N.basis
  act := M.act.tprod N.act
  regular := tensor_regular M.basis M.act N.act M.regular N.regular
  weights i := M.weights i.1 + N.weights i.2
  eigen := by
    rintro ⟨i, j⟩ z
    rw [(tensor_basis_vector M.basis N.basis i j).1, monomial_add, MonoidHom.mul_apply]
    exact tensor_eigen M.act N.act _ _ _ _ _ (M.eigen i z) (N.eigen j z)

end BMSZ.Counting.Symmetric.Marked.Cartan
