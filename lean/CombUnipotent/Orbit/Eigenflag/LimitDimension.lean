import CombUnipotent.Orbit.Eigenflag.PolynomialTails

/-! # The full dimension of the limiting negative plane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

theorem shift_range (hh : parameter_direction C P H) :
    range (H+1) = C.B.orthogonal P := by
  simpa only [zero_add,one_smul] using negative_image C.g.zero_mem
    (show P ≤ ker (0 : Module.End ℂ V) by simp) hh ⟨1,pow_one _⟩
    (one_ne_zero : (1:ℂ) ≠ 0)

/-- At stabilization the image of the shift is exactly
the image of T on the same subspace. -/
theorem eventual_image (ht : T ∈ C.g) (hk : P ≤ ker T) (hh : parameter_direction C P H) :
    (eventual T H).map (H+1) = (eventual T H).map T := by
  conv_lhs => rw [eventual_eq]
  rw [Submodule.map_comap_eq,shift_range hh]
  have hi : (eventual T H).map T ≤ C.B.orthogonal P := by
    rintro _ ⟨x,_,rfl⟩
    exact killed_perp ht hk x
  exact inf_eq_right.mpr hi

theorem limit_dimension (ht : T ∈ C.g) (hk : P ≤ ker T) (hh : parameter_direction C P H) :
    finrank ℂ (negative_limit T H) = finrank ℂ P := by
  have hd : finrank ℂ (ker (H+1)) = finrank ℂ P := by
    have h := (H+1).finrank_range_add_finrank_ker
    rw [shift_range hh,add_comm] at h
    exact Nat.add_right_cancel (h.trans (C.dim_perp P).symm)
  have hl : ker (H+1) ≤ eventual T H := by
    rw [eventual_eq]
    exact ker_le_comap _
  have ha := Parabolic.dim_image (eventual T H) (H+1)
  have hb := Parabolic.dim_image (eventual T H) T
  rw [eventual_image ht hk hh,inf_eq_left.mpr hl,hd] at ha
  exact Nat.add_left_cancel (hb.trans ha.symm)

end BMSZ.Orbit.Eigenflag
