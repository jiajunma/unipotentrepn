import CombUnipotent.Theory.WavefrontStabilizerMiddle

/-! # The quotient action is a real isometry -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable (hp : Isotropic C P)
  {g : V ≃ₗ[ℂ] V} {M : Module.End ℂ (middle C P)}

theorem middleAction_preserves (hg : Preserves C C g) (hf : g ∈ fixSpace P) :
    Preserves hp.adapted.space hp.adapted.space (middleAction hp hg hf) := by
  let m := middleAction hp hg hf
  refine ⟨rfl,rfl,fun x y ↦ ?_,fun x ↦ ?_⟩
  · have hl := fixed_perp hg hf (middle_le C P y.prop) _ (middleAction_mod hp hg hf x)
    have hr : C.B (m x) (g y - (m y).val) = 0 := by
      rw [C.B_swap,middle_le C P (m x).prop _ (middleAction_mod hp hg hf y),mul_zero]
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at hl
    rw [map_sub,sub_eq_zero] at hr
    change C.B (m x) (m y) = C.B x y
    exact hr.symm.trans (hl.symm.trans (hg.form _ _))
  apply Subtype.ext
  change C.J (m x) = (m (hp.adapted.space.J x)).val
  rw [← sub_eq_zero]
  apply Submodule.disjoint_def.mp hp.middle_disjoint
  · have h₁ := hp.real _ (middleAction_mod hp hg hf x)
    rw [map_sub,hg.real] at h₁
    have h₂ := middleAction_mod hp hg hf (hp.adapted.space.J x)
    change g (C.J x) - (m (hp.adapted.space.J x)).val ∈ P at h₂
    have h := P.sub_mem h₂ h₁
    rw [sub_sub_sub_cancel_left] at h
    exact h
  exact (middle C P).sub_mem (hp.adapted.space.J (m x)).prop (Subtype.property _)

def realMiddleAction (hg : Preserves C C g) (hf : g ∈ fixSpace P) :
    hp.adapted.space.realGroup :=
  ⟨middleAction hp hg hf,(middleAction_preserves hp hg hf).form,
    (middleAction_preserves hp hg hf).real⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
