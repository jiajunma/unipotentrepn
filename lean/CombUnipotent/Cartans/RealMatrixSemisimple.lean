import CombUnipotent.Cartans.RealMatrixRegular
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! # Normal real elements have no nontrivial generalized eigenvectors -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

def adjoint (C : ClassicalSpace V) (F G : End ℂ V) :=
  ∀ x y, C.h (F x) y = C.h x (G y)

theorem adjoint.ker {F G : End ℂ V} (h : adjoint C F G) (hc : Commute F G)
    {x : V} (hx : F x = 0) : G x = 0 := by
  have he := h (G x) x
  have hz : F (G x) = G (F x) := DFunLike.congr_fun hc.eq x
  rw [hz,hx,map_zero] at he
  by_contra hn
  exact Element.nonzero (C := C) hn (he.symm.trans (by simp [ClassicalSpace.h]))

theorem adjoint.nil {F G : End ℂ V} (h : adjoint C F G) (hc : Commute F G)
    {x : V} {n : ℕ} (hx : (F^n) x = 0) : F x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hx
    rw [hx,map_zero]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hx
    have he := h x (F x)
    rw [h.ker hc (ih hx)] at he
    by_contra hn
    exact Element.nonzero (C := C) hn (he.trans (by simp [ClassicalSpace.h]))

variable {X : End ℂ V}

theorem shifted_adjoint (hg : X ∈ C.g) (hr : C.IsReal X) (μ : ℂ) :
    adjoint C (X - μ • 1) (-C.theta X - conj μ • 1) := by
  intro x y
  have h := C.real_adjoint hg hr x y
  simp only [ClassicalSpace.h] at h ⊢
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,one_apply_eq_self,
    map_sub,map_neg,map_smul C.L,map_smulₛₗ C.J,LinearMap.sub_apply,
    LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,starRingEnd_apply,
    star_star,h]

theorem shifted_normal (hc : Commute X (C.theta X)) (μ : ℂ) :
    Commute (X - μ • 1) (-C.theta X - conj μ • 1) := by
  apply LinearMap.ext
  intro x
  have he : X (C.theta X x) = C.theta X (X x) := DFunLike.congr_fun hc.eq x
  simp only [mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    one_apply_eq_self,map_sub,map_neg,map_smul,he]
  module

theorem theta_eigen (hg : X ∈ C.g) (hr : C.IsReal X) (hc : Commute X (C.theta X))
    {μ : ℂ} {x : V} (hx : X x = μ • x) : C.theta X x = -conj μ • x := by
  have hh := (shifted_adjoint hg hr μ).ker (shifted_normal hc μ)
    (x := x) (by simp [hx])
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    one_apply_eq_self,sub_eq_zero] at hh
  rw [neg_smul,← hh,neg_neg]

theorem ordinary (hg : X ∈ C.g) (hr : C.IsReal X) (hc : Commute X (C.theta X))
    (μ : ℂ) : X.maxGenEigenspace μ ≤ X.eigenspace μ := by
  intro x hx
  obtain ⟨n,hn⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  have he := (shifted_adjoint hg hr μ).nil (shifted_normal hc μ) hn
  rw [mem_eigenspace_iff]
  simpa [sub_eq_zero] using he

end BMSZ.Counting.RealMatrix.Regular
