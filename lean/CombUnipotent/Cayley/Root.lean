import CombUnipotent.Cayley.Involutions
import Mathlib.LinearAlgebra.Lagrange

/-! # Positive square root by interpolation on the real spectrum -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Polar
open Polynomial

variable {C : ClassicalSpace V} [FiniteDimensional ℂ V]

variable {A : Module.End ℂ V}

theorem eigenbasis (hs : ∀ x y, C.h (A x) y = C.h x (A y))
    (hp : ∀ x, x ≠ 0 → 0 < (C.h (A x) x).re) :
    ∃ (b : Module.Basis (Fin (finrank ℂ V)) ℂ V) (w : Fin (finrank ℂ V) → ℝ),
      (∀ i, A (b i) = (w i : ℂ) • b i) ∧ ∀ i, 0 < w i := by
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ C.innerCore
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.innerCore.toCore
  have h : A.IsSymmetric := fun x y ↦ (hs y x).symm
  let b := h.eigenvectorBasis rfl
  let w := h.eigenvalues rfl
  have he (i) : A (b i) = (w i : ℂ) • b i := h.apply_eigenvectorBasis rfl i
  refine ⟨b.toBasis,w,he,fun i ↦ ?_⟩
  have hn := b.orthonormal.ne_zero i
  have hi := hp (b i) hn
  rw [he,ClassicalSpace.h,map_smul,LinearMap.BilinForm.smul_left,mul_re,ofReal_re,
    ofReal_im,zero_mul,sub_zero] at hi
  exact pos_of_mul_pos_left hi (C.h_pos hn).le

/-- The interpolating polynomial need not have real coefficients.
Its values on the spectrum are real, so it commutes with J. -/
theorem root (hs : ∀ x y, C.h (A x) y = C.h x (A y))
    (hp : ∀ x, x ≠ 0 → 0 < (C.h (A x) x).re)
    (hj : ∀ x, C.J (A x) = A (C.J x)) :
    ∃ q : ℂ[X], aeval A q * aeval A q = A ∧ ∀ x, C.J (aeval A q x) = aeval A q (C.J x) := by
  obtain ⟨b,w,he,hw⟩ := eigenbasis hs hp
  let s := Finset.univ.image w
  let q := Lagrange.interpolate s ofReal (fun x ↦ (Real.sqrt x : ℂ))
  have hq (i) : q.eval (w i : ℂ) = (Real.sqrt (w i) : ℂ) :=
    Lagrange.eval_interpolate_at_node _ ofReal_injective.injOn
      (Finset.mem_image_of_mem w (Finset.mem_univ i))
  refine ⟨q,b.ext (fun i ↦ ?_),?_⟩
  · rw [mul_apply_eq_comp,aeval_apply_of_mem_apply_eq_smul (he i),map_smul,
      aeval_apply_of_mem_apply_eq_smul (he i),hq,smul_smul,← ofReal_mul,
      Real.mul_self_sqrt (hw i).le,he]
  · have hh : C.J.comp (aeval A q) = (aeval A q).comp C.J := by
      apply b.ext
      intro i
      have h₁ : A (C.J (b i)) = (w i : ℂ) • C.J (b i) := by
        rw [← hj,he,map_smulₛₗ]
        simp
      rw [comp_apply,comp_apply,aeval_apply_of_mem_apply_eq_smul (he i),
        aeval_apply_of_mem_apply_eq_smul h₁,hq,map_smulₛₗ]
      simp
    exact LinearMap.congr_fun hh

end Polar

end BMSZ.Cayley
