import CombUnipotent.Symmetric.MarkedRays
import CombUnipotent.Symmetric.MarkedScalarIrrep
import CombUnipotent.Symmetric.MarkedComplexify
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Directional derivatives of scalar characters and duals of real forms -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan.Complexification
open scoped ComplexConjugate

theorem rayRate_exp {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → ℂ) (D : E → ℂ)
    (h₀ : F 0 = 1) (hm : ∀ x y, F (x + y) = F x * F y)
    (hd : ∀ x, HasDerivAt (fun t : ℝ ↦ F (t • x)) (D x) 0) (v : E) :
    F v = Complex.exp (D v) := by
  have h := RealTorus.one_parameter (fun a : ℝ ↦ F (a • v)) (D v)
    (fun a b ↦ by rw [add_smul, hm]) (by rw [zero_smul, h₀]) (hd v) 1
  simpa using h

theorem rayRate_mul {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → ℂ) (D : E → ℂ)
    (H L : E → ℂ) (h₀ : F 0 = 1) (k₀ : H 0 = 1)
    (hd : ∀ x, HasDerivAt (fun t : ℝ ↦ F (t • x)) (D x) 0)
    (hl : ∀ x, HasDerivAt (fun t : ℝ ↦ H (t • x)) (L x) 0) (v : E) :
    HasDerivAt (fun t : ℝ ↦ F (t • v) * H (t • v)) (D v + L v) 0 := by
  have h := (hd v).mul (hl v)
  simp only [zero_smul, h₀, k₀, mul_one, one_mul] at h
  exact h

theorem dualMix_add {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L]
    {R : LieSubalgebra ℝ L} (D : R →ₗ[ℝ] ℂ) (x y u v : R) :
    D (x + u) + Complex.I * D (y + v) =
  (D x + Complex.I * D y) + (D u + Complex.I * D v) := by
  simp only [map_add]
  ring

theorem dualMix_smul {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L]
    {R : LieSubalgebra ℝ L} (D : R →ₗ[ℝ] ℂ) (c : ℂ) (x y : R) :
    D (c.re • x - c.im • y) + Complex.I * D (c.im • x + c.re • y) =
  c • (D x + Complex.I * D y) := by
  simp only [map_sub, map_add, map_smul, Complex.real_smul, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im c]
  ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem realForm_dual_ext {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L]
    {R : LieSubalgebra ℝ L} (h : IsForm R) {f g : Dual ℂ L} (he : ∀ x : R, f x.val = g x.val) :
    f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, y, rfl⟩ := h.parts z
  unfold mix
  rw [map_add, map_add, map_smul, map_smul, he x, he y]

theorem coefficient_hasDerivAt {G : Type} [Group G] [IsMulCommutative G] (P : FiniteIrrep G)
    (γ : ℝ → G) (d : ℂ) (h : HasDerivAt (fun t ↦ P.character (γ t)) d 0) (v : P.V)
    (ℓ : Dual ℂ P.V) :
    HasDerivAt (fun t ↦ ℓ (P.act (γ t) v)) (ℓ (d • v)) 0 := by
  simp only [P.character_apply, map_smul, smul_eq_mul]
  exact h.mul_const (ℓ v)

theorem character_hasDerivAt {G : Type} [Group G] [IsMulCommutative G] (P : FiniteIrrep G)
    (γ : ℝ → G) (d : ℂ)
    (h : ∀ (v : P.V) (ℓ : Dual ℂ P.V), HasDerivAt (fun t ↦ ℓ (P.act (γ t) v)) (ℓ (d • v)) 0) :
    HasDerivAt (fun t ↦ P.character (γ t)) d 0 := by
  have h' := h (P.frame 1) P.frame.symm.toLinearMap
  have hd : P.frame.symm.toLinearMap (d • P.frame 1) = d := by
    simp [smul_eq_mul]
  rw [hd] at h'
  exact h'

end BMSZ.Counting.Symmetric.Marked.Cartan
