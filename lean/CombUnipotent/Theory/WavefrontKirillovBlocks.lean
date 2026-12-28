import CombUnipotent.Theory.WavefrontKirillovZero

/-! # The middle Kirillov block after the vertical correction -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (Isotropic.middle C P)}

variable {hp : Isotropic C P} (h : TangentRegular hp N X)

theorem TangentRegular.middle_middle (u v : orbitTangent hp.adapted.space N) :
    kirillov C X (h.iso (0,u,0)) (h.iso (0,v,0)) = kirillov hp.adapted.space N u v := by
  let a := orbitLift hp.adapted.space N u
  let b : realLie C := ⟨_,(middleOperator_block hp a.prop).1⟩
  have h₀ : (orbitVector C X b - h.iso (0,u,0)).val ∈ realRadical C P := by
    rw [Submodule.coe_sub,h.middle_apply]
    have he := middle_tangent_mod h.middle h.translate a
    rw [orbitLift_right] at he
    exact he
  have h₁ : (h.iso (0,v,0)).val ∈ parabolicImage C P X := by
    rw [h.middle_apply]
    exact middle_tangent h.middle h.translate h.vertical v
  have h₂ := kirillov_skew (h.iso (0,v,0)) (orbitVector C X b - h.iso (0,u,0))
  rw [kirillov_radical h₁ h₀,zero_add,map_sub,LinearMap.sub_apply,sub_eq_zero] at h₂
  rw [← h₂,kirillov_vector,h.middle_apply]
  exact (middleOperator_phase hp a.val v.val).trans (kirillov_apply u v (orbitLift_right u)).symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
