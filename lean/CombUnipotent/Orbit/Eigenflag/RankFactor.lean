import CombUnipotent.Orbit.Eigenflag.KernelImage

/-! # Factoring a first-order rank deformation through the old image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

open TrivSqZeroExt

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {n : ℕ} {M N : V →ₗ[ℂ] W}

/-- Pad a rectangular factorization with one zero column and
row. This works over a ring with nilpotents, including in rank zero. -/
theorem det_through_smaller {R : Type*} [CommRing R]
    (A : Matrix (Fin (n+1)) (Fin n) R) (B : Matrix (Fin n) (Fin (n+1)) R) :
    (A * B).det = 0 := by
  let X : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i ↦ Fin.cons 0 (A i)
  let Y : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of (Fin.cons 0 fun k ↦ B k)
  have he : X * Y = A * B := by
    ext i j
    simp [Matrix.mul_apply,Fin.sum_univ_succ,X,Y]
  have hz : X.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 (by simp [X])
  rw [← he,Matrix.det_mul,hz,zero_mul]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Split the derivative as the first variation of a factorization
through the image. -/
theorem velocity_factor (h : ∀ x, M x = 0 → N x ∈ range M) :
    ∃ (U : V →ₗ[ℂ] range M) (F : range M →ₗ[ℂ] W),
      ∀ x, N x = (U x : W) + F (M.rangeRestrict x) := by
  obtain ⟨s,hs⟩ := M.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (fun y ↦ by obtain ⟨x,hx⟩ := y.prop; exact ⟨x,Subtype.ext hx⟩))
  let L := LinearMap.id - s ∘ₗ M.rangeRestrict
  have hl (x : V) : (N ∘ₗ L) x ∈ range M := by
    apply h
    have he : M.rangeRestrict (s (M.rangeRestrict x)) = M.rangeRestrict x :=
      DFunLike.congr_fun hs _
    change M (x - s (M.rangeRestrict x)) = 0
    rw [map_sub,sub_eq_zero]
    exact (congrArg Subtype.val he).symm
  refine ⟨(N ∘ₗ L).codRestrict _ hl,N ∘ₗ s,fun x ↦ ?_⟩
  change N x = N (x - s (M.rangeRestrict x)) + N (s (M.rangeRestrict x))
  rw [map_sub,sub_add_cancel]

end BMSZ.Orbit.Eigenflag
