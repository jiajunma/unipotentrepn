import CombUnipotent.Cartans.RealMatrixSimple

/-! # Weights of a real infinitesimal element commuting with its Cartan transform -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A real Lie algebra element of simple spectrum normal for the
positive Hermitian form. This definition is uniform in the two signs. -/
structure Element (C : ClassicalSpace V) where
  op : End ℂ V
  skew : op ∈ C.g
  real : C.IsReal op
  normal : Commute op (C.theta op)
  simple : op.charpoly.Separable

variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

abbrev Weight (R : Element C) := R.op.Eigenvalues

theorem exists_vector (i : R.Weight) : ∃ x, R.op.HasEigenvector i.val x :=
  HasEigenvalue.exists_hasEigenvector i.property

omit [FiniteDimensional ℂ V] in
theorem nonzero {x : V} (h : x ≠ 0) : C.h x x ≠ 0 :=
  fun he ↦ (C.h_pos h).ne' (congrArg Complex.re he)

variable {μ : ℂ} {x : V}

theorem theta_weight (h : R.op.HasEigenvector μ x) : C.theta R.op x = (-conj μ) • x := by
  have hx := HasEigenvector.apply_eq_smul h
  have hm : R.op (C.theta R.op x) = μ • C.theta R.op x := by
    rw [← map_smul,← hx]
    exact DFunLike.congr_fun R.normal.eq x
  obtain ⟨c,hc⟩ := proportional R.simple h hm
  have he := C.real_adjoint R.skew R.real x x
  rw [hx,hc,ClassicalSpace.h,ClassicalSpace.h,map_smul C.L,map_smulₛₗ C.J,
    LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,← neg_mul] at he
  have hs : μ = -conj c := mul_right_cancel₀ (nonzero (C := C) h.2) he
  rw [hc,hs,map_neg,neg_neg,starRingEnd_apply,starRingEnd_apply,star_star]

theorem J_weight (h : R.op x = μ • x) : R.op (C.J x) = conj μ • C.J x := by
  rw [← R.real x,h,map_smulₛₗ]

theorem L_weight (h : R.op.HasEigenvector μ x) :
    R.op (C.L x) = (-conj μ) • C.L x := by
  have he := C.theta_L (C.theta R.op) x
  rw [C.theta_sq,R.theta_weight h,map_smul] at he
  exact he

theorem K_weight (h : R.op.HasEigenvector μ x) :
    R.op (C.J (C.L x)) = -μ • C.J (C.L x) := by
  simpa using R.J_weight (R.L_weight h)

theorem orthogonal {ν : ℂ} {y : V} (h : R.op.HasEigenvector μ x)
    (g : R.op.HasEigenvector ν y) (hn : μ ≠ ν) : C.h x y = 0 := by
  have he := C.real_adjoint R.skew R.real x y
  rw [HasEigenvector.apply_eq_smul h,R.theta_weight g,ClassicalSpace.h,ClassicalSpace.h,
    map_smul C.L,map_smulₛₗ C.J,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,
    map_neg,starRingEnd_apply,starRingEnd_apply,star_star,neg_mul,neg_neg] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left hn

theorem unpaired {ν : ℂ} {y : V} (h : R.op x = μ • x) (g : R.op y = ν • y)
    (hn : -μ ≠ ν) : C.B x y = 0 := by
  have he := R.skew x y
  rw [h,g,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,← add_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (fun hh ↦ hn (neg_eq_iff_add_eq_zero.mpr hh))
end Element

end BMSZ.Counting.RealMatrix.Regular
