import CombUnipotent.Analysis.SymplecticRealFrame
import CombUnipotent.Classical.HoweTrace

/-! # An adapted phase frame for every real Howe space -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
namespace Fixed
open scoped ComplexConjugate
open Complex

theorem isometry (x y : space C) :
    C.h (J C x) (J C y) = C.h x y := by
  change C.B (C.L (-C.L x)) (C.J (-C.L y)) = C.B (C.L x) (C.J y)
  rw [map_neg,LinearMap.BilinForm.neg_left,map_neg C.J,map_neg,neg_neg,C.comm,C.B_L]

theorem adapted [FiniteDimensional ℂ V] (hC : C.ε * C.d = 1) (hd : C.d = -1)
    (hl : 2 * l = finrank ℂ V) : Nonempty (Adapted C l) := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have he (x y : space C) : ⟪x,y⟫_ℝ = (C.h x y).re := by
    rw [real_inner_comm]
    rfl
  have hj (x y : space C) : ⟪J C x,J C y⟫_ℝ = ⟪x,y⟫_ℝ := by
    rw [he,he,isometry]
  have hp : Polar (J C) LinearMap.id := by
    refine ⟨J_sq hd,?_,fun _ _ ↦ rfl,fun _ ↦ rfl,?_⟩
    · intro x y
      have h := hj x (J C y)
      rw [J_sq hd,inner_neg_right] at h
      exact neg_eq_iff_eq_neg.mp h
    · intro x hx a h
      have h₁ : (1:ℝ) = a := smul_left_injective ℝ hx (by simpa using h)
      rw [← h₁]
      exact zero_lt_one
  have hf : 2 * l = finrank ℝ (space C) := hl.trans (rank hC).symm
  obtain ⟨_,U,_,hu,_⟩ := hp.diagonal hf
  let e := LinearEquiv.ofBijective (linear U.symm.toLinearEquiv.toLinearMap)
    (linear_bijective hC U.symm.toLinearEquiv)
  have hv (x : Phase l) : e (inc x) = (U.symm x : V) :=
    linear_inc U.symm.toLinearEquiv.toLinearMap x
  refine ⟨e,fun x ↦ ?_,fun x ↦ ?_,fun x y ↦ ?_⟩
  · rw [hv]
    exact (U.symm x).property
  · have h : U.symm (turn l x) = J C (U.symm x) := by
      apply U.injective
      rw [U.apply_symm_apply,hu,U.apply_symm_apply]
    rw [hv,hv,h]
    rfl
  · rw [hv,hv,← he,U.symm.inner_map_map]

theorem howe {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hd : C.IsHoweDual D)
    (hl : 2 * l = finrank ℂ V * finrank ℂ W) : Nonempty (Adapted (C.howeSpace D hd) l) := by
  exact adapted (by change (-1 : ℂ) * -1 = 1; norm_num) rfl
    (by rw [finrank_linearMap,hl])

end Fixed
end BMSZ.Analysis.Symplectic
