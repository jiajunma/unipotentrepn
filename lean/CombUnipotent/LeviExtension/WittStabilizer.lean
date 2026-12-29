import CombUnipotent.LeviExtension.WittCartan
import CombUnipotent.Classical.RealForm

/-! # The compact stabilizer preserves the complete Witt splitting -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

variable {g : V ≃ₗ[ℂ] V}

omit [FiniteDimensional ℂ V] in
theorem opposite_stable (hg : g ∈ Q.complexK)
    (he : ∀ x ∈ E, g x ∈ E) : ∀ x ∈ opposite Q E, g x ∈ opposite Q E := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨g x,he _ hx,hg.2 x⟩

omit [FiniteDimensional ℂ V] in
theorem middle_stable (hg : g ∈ Q.complexK)
    (he : ∀ x ∈ E, g.symm x ∈ E) : ∀ x ∈ middle Q E, g x ∈ middle Q E := by
  intro x hx y hy
  rw [← LinearEquiv.apply_symm_apply g y,hg.1]
  apply hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  exact Submodule.add_mem_sup (he _ hu)
    (opposite_stable (g := g.symm) (Q.complexK.inv_mem hg) he v hv)

theorem centralizes_iff (hg : g ∈ Q.complexK) :
    (∀ x, grading hE (g x) = g (grading hE x)) ↔ E.map g.toLinearMap = E := by
  constructor
  · intro h
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      apply (grading_positive hE (g v)).mp
      rw [h,grading_left hE hv]
    · intro hx
      refine ⟨g.symm x,(grading_positive hE _).mp ?_,g.apply_symm_apply _⟩
      apply g.injective
      rw [← h,g.apply_symm_apply,grading_left hE hx]
  · intro he x
    have hl : ∀ x ∈ E, g x ∈ E := fun u hu ↦ he ▸ Submodule.mem_map_of_mem hu
    have hi : ∀ x ∈ E, g.symm x ∈ E := by
      intro u hu
      rw [← he] at hu
      obtain ⟨z,hz,rfl⟩ := hu
      simpa only [LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    obtain ⟨⟨u,v,w⟩,rfl⟩ := hE.coordinates.surjective x
    simp only [coordinates_apply,map_add,grading_left hE u.prop,
      grading_middle hE v.prop,grading_right hE w.prop,grading_left hE (hl _ u.prop),
      grading_middle hE (middle_stable hg hi _ v.prop),
      grading_right hE (opposite_stable hg hl _ w.prop),map_zero,map_neg]

end BMSZ.Theory.LeviExtension.CompactBase
