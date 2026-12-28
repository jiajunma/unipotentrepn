import CombUnipotent.Theory.WavefrontFrameSection

/-! # Recovering the middle endomorphism continuously from the inducing slice -/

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

def middleProjection : V →ₗ[ℂ] middle C P :=
  (LinearMap.fst ℂ (middle C P) _).comp
    ((LinearMap.snd ℂ P _).comp hp.coordinates.symm.toLinearMap)

theorem middleProjection_coord (u : Blocks C P) :
    middleProjection hp (hp.coordinates u) = u.2.1 := by
  change (hp.coordinates.symm (hp.coordinates u)).2.1 = _
  rw [LinearEquiv.symm_apply_apply]

theorem middleProjection_left (x : P) : middleProjection hp x = 0 := by
  simpa [hp.coordinates_apply] using middleProjection_coord hp (x,0,0)

theorem middleProjection_middle (x : middle C P) : middleProjection hp x = x := by
  simpa [hp.coordinates_apply] using middleProjection_coord hp (0,x,0)

theorem middleProjection_perp (x : V) (hx : x ∈ C.B.orthogonal P) :
    x - (middleProjection hp x).val ∈ P := by
  obtain ⟨u,v,rfl⟩ := hp.split_perp hx
  rw [map_add,middleProjection_left,middleProjection_middle,zero_add,add_sub_cancel_right]
  exact u.prop

def middleRead : Chart V →ₗ[ℂ] Chart (middle C P) where
  toFun x := chart (middleProjection hp ∘ₗ chart.symm x ∘ₗ (middle C P).subtype)
  map_add' _ _ := by rw [map_add,LinearMap.add_comp,LinearMap.comp_add,map_add]
  map_smul' _ _ := by rw [map_smul,LinearMap.smul_comp,LinearMap.comp_smul,map_smul,RingHom.id_apply]

theorem middleRead_slice (hx : X ∈ hp.realTranslate N) : middleRead hp (chart X) = chart N := by
  obtain ⟨R,hr,_,rfl⟩ := hx
  change chart (middleProjection hp ∘ₗ chart.symm (chart _) ∘ₗ (middle C P).subtype) = _
  rw [LinearEquiv.symm_apply_apply]
  apply congrArg chart
  ext v
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.add_apply,hp.diagonal_middle,
    map_add,middleProjection_middle]
  rw [middleProjection_left hp ⟨R v,hr.2.2 _ (middle_le _ _ v.prop)⟩,add_zero]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
