import CombUnipotent.Orbit.Eigenflag.TopFlags

/-! # Infinitesimal lifts of the flag at a fixed ambient matrix -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- First-order rank condition on the middle quotient in a frame
moving by D, with fixed ambient operator T. The order of the bracket
is immaterial. Here it is D T^j - T^j D. -/
def middle_velocity (C : ClassicalSpace V) (T D : Module.End ℂ V)
    (j : ℕ) (P : Submodule ℂ V) : Prop :=
  ∀ z ∈ C.B.orthogonal P, (T^j) z ∈ P →
    D ((T^j) z) - (T^j) (D z) ∈ (C.B.orthogonal P).map (T^j) ⊔ P

/-- Tangent equations needed at the insertion position. -/
structure FlagVelocity (C : ClassicalSpace V) (T D : Module.End ℂ V)
    (j : ℕ) (P : Submodule ℂ V) : Prop where
  skew : D ∈ C.g
  killed : ∀ u ∈ P, T (D u) = 0
  middle : middle_velocity C T D j P

omit [FiniteDimensional ℂ V] in
/-- A lift of the moving bottom vector can be differentiated
modulo a vector perpendicular to the flag. -/
theorem velocity_lift (h : PairSpace C T j P) (hv : FlagVelocity C T D j P)
    {u : V} (hu : u ∈ P) :
    ∃ z w : V, z ∈ C.B.orthogonal P ∧ (T^j) z = u ∧
      (T^j) w = D u ∧ w - D z ∈ C.B.orthogonal P := by
  obtain ⟨z,hz,rfl⟩ := h.lift hu
  have hm := hv.middle z hz hu
  rw [sup_eq_left.mpr h.lift] at hm
  obtain ⟨y,hy,he⟩ := hm
  refine ⟨z,y + D z,hz,rfl,?_,?_⟩
  · rw [map_add,he,sub_add_cancel]
  · rwa [add_sub_cancel_right]

omit [FiniteDimensional ℂ V] in
theorem velocity_upper (h : PairSpace C T j P) (hv : FlagVelocity C T D j P)
    {u : V} (hu : u ∈ P) : D u ∈ level T j := by
  obtain ⟨_,w,_,_,hw,_⟩ := velocity_lift h hv hu
  exact ⟨mem_ker.mpr (hv.killed u hu),w,hw⟩

end BMSZ.Orbit.Eigenflag
