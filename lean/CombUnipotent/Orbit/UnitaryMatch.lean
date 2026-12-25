import CombUnipotent.Orbit.FlagDeterminant
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Matching two subspaces for the compact metric without a reality constraint -/

noncomputable section

namespace BMSZ.ClassicalSpace
open Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Mathlib takes the inner product to be linear in the second variable. -/
@[instance_reducible] def subInner (C : ClassicalSpace V) (P : Submodule ℂ V) : InnerProductSpace.Core ℂ P where
  inner x y := C.h y x
  conj_inner_symm x y := C.h_conj x y
  re_inner_nonneg x := by
    change 0 ≤ (C.h x x).re
    by_cases h : x.val = 0
    · simp [h,ClassicalSpace.h]
    · exact (C.h_pos h).le
  add_left x y z := by simp [ClassicalSpace.h]
  smul_left x y r := by simp [ClassicalSpace.h]
  definite x he := by
    apply Subtype.ext
    by_contra hn
    have hh : 0 < (C.h x x).re := C.h_pos hn
    change C.h x x = 0 at he
    rw [he,Complex.zero_re] at hh
    exact hh.false

theorem unitary_match [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (C : ClassicalSpace V) (D : ClassicalSpace W) {P : Submodule ℂ V} {Q : Submodule ℂ W}
    (hd : finrank ℂ P = finrank ℂ Q) :
    ∃ e : P ≃ₗ[ℂ] Q, ∀ x y : P, D.h (e x) (e y) = C.h x y := by
  let : NormedAddCommGroup P := (C.subInner P).toNormedAddCommGroup
  let : NormedAddCommGroup Q := (D.subInner Q).toNormedAddCommGroup
  let : InnerProductSpace ℂ P := InnerProductSpace.ofCore (C.subInner P).toCore
  let : InnerProductSpace ℂ Q := InnerProductSpace.ofCore (D.subInner Q).toCore
  let e := (stdOrthonormalBasis ℂ P).equiv (stdOrthonormalBasis ℂ Q) (finCongr hd)
  exact ⟨e.toLinearEquiv,fun x y ↦ e.inner_map_map y x⟩

end BMSZ.ClassicalSpace
