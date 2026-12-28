import CombUnipotent.Theory.WavefrontLocalKPath

/-! # The linear projection of a real velocity modulo the parabolic -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable (hp : Isotropic C P)

def flagProjection : Chart V →L[ℝ] realRadical C P :=
  let snd := ContinuousLinearMap.snd ℝ (realRadical C P) (realRadical C P)
  let last := snd.comp (ContinuousLinearMap.snd ℝ (realBlocks hp) _)
  last.comp ((wittEquiv hp).symm.toContinuousLinearMap.comp
    (realLie C).orthogonalProjectionOnto)

theorem flagProjection_witt (a : WittVariables hp) :
    flagProjection hp (wittEquiv hp a).val = a.2.2 := by
  change ((wittEquiv hp).symm ((realLie C).orthogonalProjectionOnto (wittEquiv hp a).val)).2.2 = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    ContinuousLinearEquiv.symm_apply_apply]

theorem flagProjection_correction {x : Chart V} (hx : x ∈ realLie C) :
    x - compactLift C P (flagProjection hp x) ∈ parabolicLie C P := by
  obtain ⟨⟨l,r,z⟩,h₀⟩ := (wittEquiv hp).surjective ⟨x,hx⟩
  have h₁ : (wittEquiv hp (l,r,z)).val = x := congrArg Subtype.val h₀
  rw [← h₁,flagProjection_witt,wittEquiv_apply,compactLift_eq,add_sub_add_right_eq_sub]
  exact (parabolicLie C P).sub_mem ((parabolicLie C P).add_mem
    (blocks_parabolic hp l.prop) (radical_parabolic C P r.prop)) (radical_parabolic C P z.prop)

theorem flagProjection_lift (z : realRadical C P) :
    flagProjection hp (compactLift C P z) = z := by
  have he : compactLift C P z = (wittEquiv hp (0,z,z)).val := by
    rw [wittEquiv_apply,Submodule.coe_zero,zero_add,compactLift_eq]
  rw [he,flagProjection_witt]

theorem flagProjection_zero {x : Chart V} (hx : x ∈ realLie C) :
    flagProjection hp x = 0 ↔ x ∈ parabolicLie C P := by
  have h := flagProjection_correction hp hx
  constructor
  · intro e
    simpa only [e,map_zero,sub_zero] using h
  intro he
  apply compactLift_zero
  simpa only [sub_sub_cancel] using (parabolicLie C P).sub_mem he h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
