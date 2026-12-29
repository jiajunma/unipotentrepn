import CombUnipotent.Orbit.Eigenflag.Velocity

/-! # First-order isometries for arbitrary plane velocities -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- Left-hand version of the adjoint identity for a single
classical space. Here the two symmetry signs agree. -/
theorem adjoint_left (C : ClassicalSpace V) (A : Module.End ℂ V) (x y : V) :
    C.B (C.bilAdjoint C A x) y = C.B x (A y) := by
  rw [C.B_swap y,C.bilAdjoint_spec,C.B_swap x,← mul_assoc,C.ε_sq,one_mul]

/-- An infinitesimally isotropic lift of a Grassmannian
velocity extends to a skew change of frame on the whole space. -/
theorem skew_frame (C : ClassicalSpace V) (P : Submodule ℂ V) (f : P →ₗ[ℂ] V)
    (h : ∀ u v : P, C.B (f u) v + C.B u (f v) = 0) :
    ∃ D ∈ C.g, ∀ u : P, D u = f u := by
  obtain ⟨p,hp⟩ := P.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr P.subtype_injective)
  let F := f.comp p
  let Q : Module.End ℂ V := LinearMap.id - P.subtype.comp p
  let D := F - (C.bilAdjoint C F).comp Q
  refine ⟨D,?_,?_⟩
  · intro x y
    change C.B (F x - C.bilAdjoint C F (Q x)) y + C.B x (F y - C.bilAdjoint C F (Q y)) = 0
    rw [BilinForm.sub_left,map_sub,adjoint_left,C.bilAdjoint_spec]
    change C.B (F x) y - C.B (x - (p x : V)) (F y) +
      (C.B x (F y) - C.B (F x) (y - (p y : V))) = 0
    rw [BilinForm.sub_left,map_sub]
    have he : C.B (F x) (p y) + C.B (p x) (F y) = 0 := h (p x) (p y)
    linear_combination he
  · intro u
    have he : p u = u := DFunLike.congr_fun hp u
    change f (p u) - C.bilAdjoint C F (↑u - (p u : V)) = f u
    rw [he,sub_self,map_zero,sub_zero]

end BMSZ.Orbit.Eigenflag
