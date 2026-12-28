import CombUnipotent.Theory.WavefrontKirillovEquiv
import CombUnipotent.Theory.WavefrontKirillovTrace

/-! # Zero and transverse entries of the Kirillov form -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (Isotropic.middle C P)}

variable {hp : Isotropic C P} (h : TangentRegular hp N X)

theorem kirillov_radical {u v : orbitTangent C X} (hu : u.val ∈ parabolicImage C P X)
    (hv : v.val ∈ realRadical C P) : kirillov C X u v = 0 := by
  obtain ⟨a,ha,he⟩ := hu
  exact (kirillov_apply u v he).trans (parabolic_zero ha hv)

theorem TangentRegular.vertical_apply (r : realRadical C P) :
    (h.iso (r,0,0)).val = r.val := by
  simp only [TangentRegular.iso_apply,Submodule.coe_zero,map_zero,zero_add,add_zero]

theorem TangentRegular.middle_apply (u : orbitTangent hp.adapted.space N) :
    (h.iso (0,u,0)).val = middleOperator hp u.val := by
  simp only [TangentRegular.iso_apply,Submodule.coe_zero,map_zero,add_zero]

theorem TangentRegular.horizontal_apply (z : realRadical C P) :
    (h.iso (0,0,z)).val = orbitDifferential X (compactLift C P z) := by
  simp only [TangentRegular.iso_apply,Submodule.coe_zero,map_zero,zero_add]

theorem TangentRegular.vertical_vertical (r s : realRadical C P) :
    kirillov C X (h.iso (r,0,0)) (h.iso (s,0,0)) = 0 :=
  kirillov_radical (by rw [h.vertical_apply];exact h.vertical r.prop)
    (by rw [h.vertical_apply];exact s.prop)

theorem TangentRegular.middle_vertical (u : orbitTangent hp.adapted.space N)
    (r : realRadical C P) :
    kirillov C X (h.iso (0,u,0)) (h.iso (r,0,0)) = 0 :=
  kirillov_radical (by rw [h.middle_apply];exact middle_tangent h.middle h.translate h.vertical u)
    (by rw [h.vertical_apply];exact r.prop)

theorem TangentRegular.horizontal_vertical (z r : realRadical C P) :
    kirillov C X (h.iso (0,0,z)) (h.iso (r,0,0)) = radicalPhase C P z r := by
  rw [kirillov_apply _ _ (h.horizontal_apply z).symm,h.vertical_apply,compactLift_phase]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
