import CombUnipotent.CountingProof.DualOperatorExp
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.LinearAlgebra.Basis.Defs

/-! # Transport and diagonalization of the standard exponential

An intertwiner of the infinitesimal actions takes every term of
the exponential series to its counterpart. In particular a change
of basis and evaluation on an eigenbasis commute with exponentiation.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

variable {X : Module.End ℂ V} {Y : Module.End ℂ W}

theorem operator_transport (u : V →ₗ[ℂ] W) (h : ∀ v, u (X v) = Y (u v)) (v : V) :
    u (operatorExp X v) = operatorExp Y (u v) := by
  have hp (r : ℕ) : u ((X^r) v) = (Y^r) (u v) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', pow_succ' Y, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearMap.comp_apply, LinearMap.comp_apply, h, ih]
  have hs := (LinearMap.toContinuousLinearMap u).hasSum (operator_series X v)
  simp only [LinearMap.coe_toContinuousLinearMap', map_smul, hp] at hs
  exact hs.unique (operator_series Y (u v))

theorem linearExp_equiv (u : V ≃ₗ[ℂ] W) (h : ∀ v, u (X v) = Y (u v)) :
    (linearExp X).trans u = u.trans (linearExp Y) :=
  LinearEquiv.ext (operator_transport u.toLinearMap h)

theorem linearExp_eigen {c : ℂ} {v : V} (h : X v = c • v) :
    linearExp X v = Complex.exp c • v := by
  have hp (r : ℕ) : (X^r) v = c^r • v := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul,
        h, smul_smul, pow_succ]
  have hs := operator_series X v
  simp only [hp, smul_smul] at hs
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
  simp only [smul_eq_mul, ← Complex.exp_eq_exp_ℂ] at ht
  exact hs.unique ht

theorem linearExp_basis {ι : Type*} (b : Basis ι ℂ V) (c : ι → ℂ)
    (h : ∀ i, X (b i) = c i • b i) (i : ι) :
    linearExp X (b i) = Complex.exp (c i) • b i :=
  linearExp_eigen (h i)

end BMSZ.Counting.DualGroup
