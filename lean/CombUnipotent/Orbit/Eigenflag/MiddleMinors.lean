import CombUnipotent.Orbit.Eigenflag.KernelImage

/-! # The first-order middle rank condition from the actual subquotient -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- The middle power as a map out of the perpendicular and
into the ambient quotient. Its rank is the rank on the middle. -/
def middle_map (C : ClassicalSpace V) (P : Submodule ℂ V) (A : Module.End ℂ V) :
    C.B.orthogonal P →ₗ[ℂ] V ⧸ P := P.mkQ ∘ₗ A ∘ₗ (C.B.orthogonal P).subtype

theorem middle_rank (C : ClassicalSpace V) (T : Module.End ℂ V) (P : Submodule ℂ V) (j : ℕ) :
    finrank ℂ (range (middle_map C P (T^j))) = residualRank C T P j := by
  have he := Parabolic.dim_image ((C.B.orthogonal P).map (T^j)) P.mkQ
  rw [Submodule.ker_mkQ,inf_comm] at he
  rw [middle_map,range_comp,range_comp,Submodule.range_subtype,residualRank,modDim]
  omega

omit [FiniteDimensional ℂ V] in
theorem in_middle {z : V} :
    P.mkQ z ∈ range (middle_map C P A) ↔ z ∈ (C.B.orthogonal P).map A ⊔ P := by
  constructor
  · rintro ⟨x,hx⟩
    change P.mkQ (A x) = P.mkQ z at hx
    have hm : z - A x ∈ P := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change P.mkQ (z - A x) = 0
      rw [map_sub,hx,sub_self]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,x.prop,rfl⟩,_,hm,add_sub_cancel _ _⟩
  · intro h
    obtain ⟨_,⟨u,hu,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    refine ⟨⟨u,hu⟩,?_⟩
    have hh : P.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hv
    rw [map_add P.mkQ,hh,add_zero]
    rfl

/-- Let A move the plane and F its perpendicular. In these
frames the derivative of the middle power is T^j F - A T^j.
Its minors give the lift relation even for unrelated extensions
of the two frame velocities away from their domains. -/
theorem middle_velocity_of_minors {F : Module.End ℂ V} (hd : D ∈ C.g)
    (ha : ∀ u ∈ P, D u = A u)
    (hf : ∀ u ∈ P, ∀ z ∈ C.B.orthogonal P, C.B (A u) z + C.B u (F z) = 0)
    (hm : minor_equations (middle_map C P (T^j))
      (middle_map C P (T^j * F - A * T^j)) (residualRank C T P j)) :
    middle_velocity C T D j P := by
  intro z hz hu
  rw [← middle_rank] at hm
  have he : middle_map C P (T^j) ⟨z,hz⟩ = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hu
  have hv := kernel_image hm he
  change P.mkQ ((T^j) (F z) - A ((T^j) z)) ∈ range (middle_map C P (T^j)) at hv
  rw [in_middle,← ha _ hu] at hv
  have hw : F z - D z ∈ C.B.orthogonal P := by
    rw [BilinForm.mem_orthogonal_iff]
    intro u h
    have eq := hd u z
    rw [ha _ h] at eq
    rw [map_sub]
    linear_combination hf u h z hz - eq
  have hg : (T^j) (F z - D z) ∈ (C.B.orthogonal P).map (T^j) ⊔ P :=
    Submodule.mem_sup_left ⟨_,hw,rfl⟩
  rw [map_sub] at hg
  convert Submodule.sub_mem _ hg hv using 1
  abel

end BMSZ.Orbit.Eigenflag
