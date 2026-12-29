import CombUnipotent.Orbit.Eigenflag.OppositeLimit

/-! # Polynomial frames and the negative Cartan involution -/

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

omit [FiniteDimensional ℂ V] in
/-- On a graph transformed by minus the Cartan involution, the
positive plane is the Cartan image of the original negative plane. -/
theorem cartan_negative (C : ClassicalSpace V) (A : Module.End ℂ V) (s : ℂ) :
    Module.End.eigenspace (-C.theta A) s =
      (Module.End.eigenspace A (-s)).map C.L := by
  rw [cartan_image]
  ext x
  constructor
  · intro h
    have e := congrArg C.S (Module.End.mem_eigenspace_iff.mp h)
    rw [LinearMap.neg_apply,C.theta_apply,map_neg,C.S_sq,map_smul,neg_eq_iff_eq_neg] at e
    exact ⟨C.S x,Module.End.mem_eigenspace_iff.mpr (by rw [e,neg_smul]),C.S_sq _⟩
  · rintro ⟨y,hy,rfl⟩
    rw [Module.End.mem_eigenspace_iff,LinearMap.neg_apply,C.theta_apply,C.S_sq,
      Module.End.mem_eigenspace_iff.mp hy,map_smul,neg_smul,neg_neg]

omit [FiniteDimensional ℂ V] in
theorem cartan_frame (C : ClassicalSpace V) {L : ℂ → Submodule ℂ V}
    (hp : PlaneLimit L P) : PlaneLimit (fun s ↦ (L s).map C.L) (P.map C.L) := by
  obtain ⟨f,hf,he,hl⟩ := hp
  simp only [cartan_image]
  let g : P.map C.S →ₗ[ℂ] P :=
    (C.S.domRestrict _).codRestrict P (by
      rintro ⟨_,x,hx,rfl⟩
      change C.S (C.S x) ∈ P
      rwa [C.S_sq])
  have hg : Function.Surjective g := by
    intro x
    refine ⟨⟨C.S x,_,x.prop,rfl⟩,Subtype.ext (C.S_sq x)⟩
  refine ⟨fun s ↦ C.S ∘ₗ f s ∘ₗ g,fun x l ↦ hf (g x) (l ∘ₗ C.S),?_,?_⟩
  · change C.S ∘ₗ f 0 ∘ₗ g = _
    rw [he]
    exact LinearMap.ext (fun x ↦ C.S_sq x)
  · filter_upwards [hl] with s hs
    rw [← hs,LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hg)]

end BMSZ.Orbit.Eigenflag
