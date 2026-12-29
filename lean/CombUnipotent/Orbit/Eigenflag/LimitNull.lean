import CombUnipotent.Orbit.Eigenflag.LimitChain

/-! # The negative plane gives a null line in either exceptional gap -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

variable {z y : V} {Q : Submodule ℂ V}

/-- Orthogonal exception. The limiting vector itself is null. -/
theorem negative_null_zero (ht : T ∈ C.g) (hs : C.ε * (-1)^0 = 1)
    (hh : parameter_direction C P H) (hz : z ∈ negative_limit T H) : C.B z z = 0 := by
  obtain ⟨y,_,hy,_⟩ := negative_chain hz
  have ha : C.B z (T y) = 0 := killed_perp ht le_rfl y z hz.1
  rw [hy,map_add] at ha
  have e := hh.1 z z
  rw [pow_zero,mul_one] at hs
  rw [C.B_swap z,hs,one_mul] at e
  linear_combination ha - e / 2

/-- Symplectic exception. Subtract a perpendicular lift of H z
from the second coefficient. The result is null for the form on lifts. -/
theorem negative_null_one (ht : T ∈ C.g) (hs : C.ε * (-1)^1 = 1)
    (h : PairSpace C T 1 P) (hh : parameter_direction C P H)
    (hz : z ∈ negative_limit T H) :
    ∃ x, T x = z ∧ C.B z x = 0 := by
  obtain ⟨y,w,hy,hw⟩ := negative_chain hz
  have hp := direction_on_kernel ht h.upper hh hz.1
  obtain ⟨b,hb,he⟩ := h.lift hp
  rw [pow_one] at he
  refine ⟨y-b,by rw [map_sub,he,hy,add_sub_cancel_left],?_⟩
  have e := gap_symm ht hs y b
  change C.B ((T^1) b) y = C.B ((T^1) y) b at e
  rw [pow_one,he,hy,map_add,LinearMap.add_apply,
    show C.B (H z) b = 0 from hb _ hp,zero_add] at e
  rw [map_sub,negative_pairing ht hh hz.1 hw,e,sub_self]

theorem negative_null_lift (ht : T ∈ C.g) (hj : j ≤ 1) (hs : C.ε * (-1)^j = 1)
    (h : PairSpace C T j P) (hh : parameter_direction C P H)
    (hz : z ∈ negative_limit T H) :
    ∃ x, (T^j) x = z ∧ gap_form C T j x x = 0 := by
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl|rfl
  · exact ⟨z,rfl,negative_null_zero ht hs hh hz⟩
  · obtain ⟨x,hx,e⟩ := negative_null_one ht hs h hh hz
    refine ⟨x,by rw [pow_one,hx],?_⟩
    change C.B ((T^1) x) x = 0
    rw [pow_one,hx,e]

end BMSZ.Orbit.Eigenflag
