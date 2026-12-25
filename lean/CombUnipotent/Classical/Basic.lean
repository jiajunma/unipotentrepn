import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# Classical spaces (BMSZ, §4.1)

The conjugate-linear map J defines the real form on the isometry group.
The linear map L defines its Cartan involution. The form h is linear in its
first variable, as in Lemma 4.1. Nondegeneracy is a consequence of positivity.
-/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace BMSZ

/-- A classical space, before prescribing dimensions or choosing a covering group. -/
structure ClassicalSpace (V : Type*) [AddCommGroup V] [Module ℂ V] where
  ε : ℂ
  d : ℂ
  ε_sq : ε * ε = 1
  d_sq : d * d = 1
  B : LinearMap.BilinForm ℂ V
  J : V →ₗ⋆[ℂ] V
  L : Module.End ℂ V
  B_swap (x y : V) : B y x = ε * B x y
  J_sq (x : V) : J (J x) = (ε * d) • x
  L_sq (x : V) : L (L x) = d • x
  B_J (x y : V) : B (J x) (J y) = conj (B x y)
  B_L (x y : V) : B (L x) (L y) = B x y
  comm (x : V) : J (L x) = L (J x)
  pos (x : V) : x ≠ 0 → 0 < (B (L x) (J x)).re

namespace ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

/-- The phase of the positive L-eigenspace. -/
def phase (d : ℂ) : ℂ := if d = 1 then 1 else I

/-- Normalized grading, with eigenvalues ±1 for every type. -/
def S : Module.End ℂ V := (phase C.d)⁻¹ • C.L

/-- The positive Hermitian form, linear in the first variable. -/
def h (x y : V) : ℂ := C.B (C.L x) (C.J y)

/-- The Hermitian form of signature (p,q), determined by B and J. -/
def H (x y : V) : ℂ := phase C.d * C.B x (C.J y)

open LinearMap.BilinForm

theorem ε_cases : C.ε = 1 ∨ C.ε = -1 := mul_self_eq_one_iff.mp C.ε_sq

theorem d_cases : C.d = 1 ∨ C.d = -1 := mul_self_eq_one_iff.mp C.d_sq

theorem phase_sq : phase C.d * phase C.d = C.d := by
  rcases C.d_cases with h | h <;> norm_num [h, phase, Complex.I_mul_I]

theorem phase_inv : (phase C.d)⁻¹ = C.d * phase C.d := by
  rcases C.d_cases with h | h <;> norm_num [h, phase]

theorem phase_conj : conj (phase C.d) = (phase C.d)⁻¹ := by
  rw [C.phase_inv]
  rcases C.d_cases with h | h <;> norm_num [h, phase]

theorem phase_inv_sq : (phase C.d)⁻¹ * (phase C.d)⁻¹ = C.d := by
  rw [← mul_inv, C.phase_sq]
  exact inv_eq_of_mul_eq_one_right C.d_sq

theorem phase_ne_zero : phase C.d ≠ 0 := by
  rcases C.d_cases with h | h <;> norm_num [h, phase]

theorem J_surjective : Function.Surjective C.J := by
  intro x
  refine ⟨C.J ((C.ε * C.d) • x), ?_⟩
  rw [C.J_sq, smul_smul, mul_mul_mul_comm C.ε C.d C.ε C.d, C.ε_sq, C.d_sq, mul_one, one_smul]

theorem J_injective : Function.Injective C.J := by
  have hinv (x : V) : (C.ε * C.d) • C.J (C.J x) = x := by
    rw [C.J_sq, smul_smul, mul_mul_mul_comm C.ε C.d C.ε C.d, C.ε_sq, C.d_sq, mul_one, one_smul]
  exact Function.LeftInverse.injective (g := fun x ↦ (C.ε * C.d) • C.J x) hinv

theorem L_move (x y : V) : C.B (C.L x) y = C.d * C.B x (C.L y) := by
  rw [← C.B_L (C.L x) y, C.L_sq, smul_left]

theorem S_apply (x : V) : C.S x = (phase C.d)⁻¹ • C.L x := rfl

theorem L_eq_phase_S (x : V) : C.L x = phase C.d • C.S x := by
  rw [C.S_apply, smul_smul, mul_inv_cancel₀ C.phase_ne_zero, one_smul]

theorem S_sq (x : V) : C.S (C.S x) = x := by
  rw [C.S_apply, C.S_apply, map_smul, C.L_sq, smul_smul, C.phase_inv_sq,
    smul_smul, C.d_sq, one_smul]

theorem B_S (x y : V) : C.B (C.S x) (C.S y) = C.d * C.B x y := by
  rw [C.S_apply, C.S_apply, smul_left, smul_right, C.B_L, ← mul_assoc, C.phase_inv_sq]

theorem S_move (x y : V) : C.B (C.S x) y = C.d * C.B x (C.S y) := by
  simpa only [C.S_sq] using C.B_S x (C.S y)

theorem J_S (x : V) : C.J (C.S x) = C.d • C.S (C.J x) := by
  rw [C.S_apply, C.S_apply, map_smulₛₗ, C.comm, smul_smul]
  change (conj ((phase C.d)⁻¹)) • _ = _
  rw [map_inv₀, C.phase_conj, inv_inv, C.phase_inv, ← mul_assoc, C.d_sq, one_mul]

theorem h_conj (x y : V) : conj (C.h x y) = C.h y x := by
  unfold h
  rw [← C.B_J, C.comm, C.J_sq, smul_right, C.B_swap y (C.L (C.J x))]
  calc
    _ = (C.ε * C.ε) * (C.d * C.B y (C.L (C.J x))) := by ring
    _ = _ := by rw [C.ε_sq, one_mul, ← C.L_move]

theorem H_conj (x y : V) : conj (C.H x y) = C.H y x := by
  unfold H
  rw [map_mul, C.phase_conj, ← C.B_J, C.J_sq, smul_right, C.B_swap y (C.J x), C.phase_inv]
  calc
    _ = C.ε * C.ε * (C.d * C.d) * (phase C.d * C.B y (C.J x)) := by ring
    _ = _ := by rw [C.d_sq, C.ε_sq, mul_one, one_mul]

theorem H_S (x y : V) : C.H (C.S x) y = C.h x y := by
  unfold H h
  rw [C.S_apply, smul_left, ← mul_assoc, mul_inv_cancel₀ C.phase_ne_zero, one_mul]

theorem h_pos {x : V} (hx : x ≠ 0) : 0 < (C.h x x).re := C.pos x hx

theorem nondegenerate : C.B.Nondegenerate := by
  have left : ∀ x, (∀ y, C.B x y = 0) → x = 0 := by
    intro x hB
    by_contra hx
    have hpos := C.pos x hx
    rw [C.L_move, hB, mul_zero, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  refine ⟨left, fun y hy ↦ left y fun x ↦ ?_⟩
  rw [C.B_swap x y, hy, mul_zero]

/-- The complex isometry Lie algebra, as a submodule of endomorphisms. -/
def g : Submodule ℂ (Module.End ℂ V) where
  carrier := {A | ∀ x y, C.B (A x) y + C.B x (A y) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A D ha hd x y
    rw [LinearMap.add_apply, LinearMap.add_apply, add_left, add_right,
      add_add_add_comm, ha x y, hd x y, add_zero]
  smul_mem' := by
    intro a A ha x y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_left, smul_right,
      ← mul_add, ha x y, mul_zero]

/-- The complex -1 Cartan summand, used in the complex moment maps. -/
def p : Submodule ℂ (Module.End ℂ V) where
  carrier := {A | A ∈ C.g ∧ ∀ x, C.S (A x) = -A (C.S x)}
  zero_mem' := ⟨C.g.zero_mem, by simp⟩
  add_mem' := by
    rintro A D ⟨ha, hA⟩ ⟨hd, hD⟩
    refine ⟨C.g.add_mem ha hd, fun x ↦ ?_⟩
    rw [LinearMap.add_apply, map_add, hA, hD, LinearMap.add_apply, neg_add]
  smul_mem' := by
    rintro a A ⟨ha, hA⟩
    refine ⟨C.g.smul_mem a ha, fun x ↦ ?_⟩
    rw [LinearMap.smul_apply, map_smul, hA, LinearMap.smul_apply, smul_neg]

end ClassicalSpace
end BMSZ
