import CombUnipotent.Theory.PrincipalFlagTriangular
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # The unipotent kernel in the full defining representation -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

open Polynomial

theorem triangular_nilpotent {ι : Type} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι ℂ} (hM : M.IsUpperTriangular) :
    IsNilpotent M ↔ ∀ i, M i i = 0 := by
  constructor
  · rintro ⟨m,hm⟩ i
    have hp (k : ℕ) : (M^k).diag i = (M i i)^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,Matrix.IsUpperTriangular.diag_mul (hM.pow k) hM,Pi.mul_apply,ih,pow_succ]
        rfl
    exact eq_zero_of_pow_eq_zero ((hp m).symm.trans (by rw [hm]; rfl))
  intro hd
  have hp : M.charpoly = X ^ Fintype.card ι := by
    rw [Matrix.charpoly_of_isUpperTriangular _ hM]
    simp [hd]
  refine ⟨Fintype.card ι,?_⟩
  have hc := Matrix.aeval_self_charpoly M
  rw [hp,map_pow,aeval_X] at hc
  exact hc

theorem upper_unipotent {ι : Type} [Fintype ι] [LinearOrder ι]
    {M : Matrix ι ι ℂ} (hM : M.IsUpperTriangular) :
    IsNilpotent (M - 1) ↔ ∀ i, M i i = 1 := by
  have h : (M-1).IsUpperTriangular := by
    intro i j hij
    rw [Matrix.sub_apply,hM hij,Matrix.one_apply_ne (show i ≠ j from ne_of_gt hij),sub_zero]
  rw [triangular_nilpotent h]
  simp [sub_eq_zero]

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}

namespace Adapted
variable (A : Adapted F r) (g : minimal D F e)

include A in
theorem unipotent (hr : r ≤ 1) (hd : LinearMap.det (D.act g.val).val.toLinearMap = 1) :
    IsNilpotent ((D.act g.val).val.toLinearMap - 1) ↔ diagonal D F e g = 1 := by
  let t := LinearMap.toMatrixAlgEquiv (A.basis e)
  have he : IsNilpotent ((D.act g.val).val.toLinearMap - 1) ↔
      IsNilpotent (A.matrix g - 1) := by
    change _ ↔ IsNilpotent (t (D.act g.val).val.toLinearMap - 1)
    rw [← map_one t,← map_sub]
    constructor
    · rintro ⟨m,hm⟩
      exact ⟨m,by rw [← map_pow,hm,map_zero]⟩
    rintro ⟨m,hm⟩
    exact ⟨m,t.injective (by rw [map_pow,hm,map_zero])⟩
  rw [he,upper_unipotent (A.triangular g hr)]
  refine ⟨fun hp ↦ ?_, A.all_one g hr hd⟩
  funext i
  apply Units.ext
  rw [diagonal_entry]
  have h := hp (left (e i))
  rw [A.left_block,Complex.ofReal_eq_one] at h
  exact h

end Adapted

end BMSZ.Theory.PrincipalFlag
