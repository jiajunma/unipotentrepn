import CombUnipotent.Cayley.Preserved

/-! # An invertible intertwiner commuting with both the real and Cartan operators -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Normal

variable {C : ClassicalSpace V} (t : Normal C)

variable {s t : Normal C} {u v : Module.End ℂ V}
open Reflection

theorem positive_add (h : ∀ x, C.h (u x) (v x) = C.h x x) : Function.Injective (u+v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x he
  by_contra hn
  have hh := C.h_pos hn
  have hl : 0 ≤ (C.h (v x) (v x)).re := by
    by_cases h : v x = 0
    · simp [h,ClassicalSpace.h]
    exact (C.h_pos h).le
  rw [← h,eq_neg_of_add_eq_zero_left (show u x + v x = 0 from he),ClassicalSpace.h,
    map_neg,LinearMap.BilinForm.neg_left,neg_re] at hh
  exact (not_lt.mpr (neg_nonpos.mpr hl)) hh

variable [FiniteDimensional ℂ V]

theorem average (hm : Matches s t u) (hu : ∀ x y, C.B (u x) (u y) = C.B x y)
    (h : j C u = u ∨ l C u = u) :
    ∃ f : V ≃ₗ[ℂ] V, Matches s t f.toLinearMap ∧
      (∀ x, C.J (f x) = f (C.J x)) ∧ ∀ x, C.L (f x) = f (C.L x) := by
  rcases h with h|h
  · have hi : Function.Injective (l C u + u) := by
      apply positive_add (C := C)
      intro x
      rw [ClassicalSpace.h,← on_L,l_sq,(j_fixed _ _).mp h,hu]
      rfl
    refine ⟨LinearEquiv.ofInjectiveEndo _ hi,hm.l_map.add hm,(j_fixed C (l C u + u)).mp ?_,
      (l_fixed C (l C u + u)).mp ?_⟩
    · rw [map_add,commute,h]
    · rw [map_add,l_sq,add_comm]
  · have hi : Function.Injective (u + j C u) := by
      apply positive_add (C := C)
      intro x
      rw [ClassicalSpace.h,(l_fixed _ _).mp h,← on_J,j_sq,hu]
      rfl
    refine ⟨LinearEquiv.ofInjectiveEndo _ hi,hm.add hm.j_map,(j_fixed C (u + j C u)).mp ?_,
      (l_fixed C (u + j C u)).mp ?_⟩
    · rw [map_add,j_sq,add_comm]
    · rw [map_add,← commute,h]

end Normal

end BMSZ.Cayley
