import CombUnipotent.LeviExtension.WittGrading

/-! # Reality and Cartan sign of the split grading -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

theorem grading_real (x : V) : Q.J (grading hE x) = grading hE (Q.J x) := by
  obtain ⟨⟨u,v,w⟩,rfl⟩ := hE.coordinates.surjective x
  simp only [coordinates_apply,map_add,grading_left hE u.prop,
    grading_middle hE v.prop,grading_right hE w.prop,
    grading_left hE (hE.real _ u.prop),grading_middle hE (hE.adapted.real _ v.prop),
    grading_right hE (hE.partner.real _ w.prop),map_zero,map_neg]

theorem grading_L (x : V) : Q.L (grading hE x) = -grading hE (Q.L x) := by
  obtain ⟨⟨u,v,w⟩,rfl⟩ := hE.coordinates.surjective x
  have hu : Q.L u ∈ opposite Q E := ⟨u,u.prop,rfl⟩
  have hw : Q.L w ∈ E := by
    obtain ⟨y,hy,e⟩ := w.prop
    rw [← e,Q.L_sq]
    exact E.smul_mem _ hy
  simp only [coordinates_apply,map_add,grading_left hE u.prop,
    grading_middle hE v.prop,grading_right hE w.prop,
    grading_right hE hu,grading_middle hE (hE.adapted.cartan _ v.prop),
    grading_left hE hw,map_zero,map_neg,neg_add,neg_neg,neg_zero]

theorem grading_cartan : grading hE ∈ Q.p := by
  refine ⟨hE.diagonal_skew 1 hE.adapted.space.g.zero_mem,fun x ↦ ?_⟩
  rw [Q.S_apply,Q.S_apply,map_smul,grading_L,smul_neg]

end BMSZ.Theory.LeviExtension.CompactBase
