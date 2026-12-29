import CombUnipotent.Orbit.Eigenflag.PositivePlane

/-! # The image and nullity of the negative shift -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

/-- The two opposite eigenspaces are dual at a nonzero
parameter. In particular the shifted operator has image
exactly the perpendicular of the positive plane. -/
theorem negative_image (ht : T ∈ C.g) (hk : P ≤ ker T)
    (hh : parameter_direction C P H) (hn : IsNilpotent T) (hs : s ≠ 0) :
    range (T + s • (H + 1)) = C.B.orthogonal P := by
  have he : C.B.orthogonal (range (T + s • (H + 1))) = P := by
    rw [← positive_plane ht hn hk hh hs]
    ext u
    rw [BilinForm.mem_orthogonal_iff,Module.End.mem_eigenspace_iff]
    have he (v : V) : C.B ((T + s • (H + 1)) v) u = C.B v (s • u - (T + s • H) u) := by
      rw [smul_add,← add_assoc,LinearMap.add_apply,BilinForm.add_left,
        eq_neg_of_add_eq_zero_left (C.g.add_mem ht (C.g.smul_mem s hh.1) v u),
        LinearMap.smul_apply,one_apply_eq_self,BilinForm.smul_left,map_sub,
        BilinForm.smul_right,neg_add_eq_sub]
    constructor
    · intro h
      refine (sub_eq_zero.mp (C.nondegenerate.2 _ ?_)).symm
      exact fun v ↦ (he v).symm.trans (h _ ⟨v,rfl⟩)
    · rintro h _ ⟨v,rfl⟩
      rw [he,h,sub_self,map_zero]
  rw [← he,BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)]

theorem negative_dimension (ht : T ∈ C.g) (hk : P ≤ ker T)
    (hh : parameter_direction C P H) (hn : IsNilpotent T) (hs : s ≠ 0) :
    finrank ℂ (ker (T + s • (H + 1))) = finrank ℂ P := by
  have hr := (T + s • (H + 1)).finrank_range_add_finrank_ker
  rw [negative_image ht hk hh hn hs,add_comm] at hr
  exact Nat.add_right_cancel (hr.trans (C.dim_perp P).symm)

end BMSZ.Orbit.Eigenflag
