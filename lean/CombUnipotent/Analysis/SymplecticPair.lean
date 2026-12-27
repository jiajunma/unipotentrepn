import CombUnipotent.Analysis.OscillatorHom
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Diagonalization of a positive symplectic operator in real coordinates

The sign convention uses J(q,p)=(-p,q), the negative of the paper's L on Hom.
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A J : Module.End ℝ E} {n : ℕ}

structure Polar (J A : Module.End ℝ E) : Prop where
  quarter : ∀ x, J (J x) = -x
  skew : ∀ x y, ⟪J x,y⟫_ℝ = -⟪x,J y⟫_ℝ
  symmetric : A.IsSymmetric
  reverse : ∀ x, A (J (A x)) = J x
  positive : ∀ x : E, x ≠ 0 → ∀ a : ℝ, A x = a • x → 0 < a

variable (P : Polar J A)

namespace Polar
include P

theorem rotate (x y : E) : ⟪J x, J y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [P.skew,P.quarter,inner_neg_right,neg_neg]

theorem perp (x : E) : ⟪x,J x⟫_ℝ = 0 := by
  have h := P.skew x x
  rw [real_inner_comm] at h
  linarith

theorem norm (x : E) : ‖J x‖ = ‖x‖ := by
  have h := P.rotate x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem partner (x : E) (a : ℝ) (ha : 0 < a) (hx : A x = a • x) :
    A (J x) = a⁻¹ • J x := by
  have h := P.reverse x
  rw [hx,map_smul,map_smul] at h
  exact (inv_smul_eq_iff₀ ha.ne').mpr h.symm |>.symm

variable [FiniteDimensional ℝ E]

theorem expanding (V : Submodule ℝ E) (hV : 0 < finrank ℝ V)
    (hA : ∀ x ∈ V, A x ∈ V) (hJ : ∀ x ∈ V, J x ∈ V) :
    ∃ (x : E) (w : ℝ), x ∈ V ∧ ‖x‖ = 1 ∧ 0 ≤ w ∧ A x = exp w • x ∧
      A (J x) = exp (-w) • J x := by
  let B : Module.End ℝ V := A.restrict hA
  have hB : B.IsSymmetric := fun x y ↦ P.symmetric (x : E) y
  let i : Fin (finrank ℝ V) := ⟨0,hV⟩
  let x : V := hB.eigenvectorBasis rfl i
  let a : ℝ := hB.eigenvalues rfl i
  have h : A x = a • (x : E) :=
    congrArg (fun y : V ↦ (y : E)) (hB.apply_eigenvectorBasis rfl i)
  have hn : ‖(x : E)‖ = 1 := (hB.eigenvectorBasis rfl).orthonormal.norm_eq_one i
  have ha := P.positive x (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)) a h
  have hk := P.partner _ _ ha h
  rcases le_total 0 (log a) with he | he
  · exact ⟨x,log a,x.property,hn,he,by rwa [exp_log ha],by rwa [exp_neg,exp_log ha]⟩
  · refine ⟨J x,-log a,hJ x x.property,by rw [P.norm,hn],neg_nonneg.mpr he,?_,?_⟩
    · rwa [exp_neg,exp_log ha]
    · rw [P.quarter,map_neg,h,neg_neg,exp_log ha,smul_neg]

end Polar
end BMSZ.Analysis.Symplectic
