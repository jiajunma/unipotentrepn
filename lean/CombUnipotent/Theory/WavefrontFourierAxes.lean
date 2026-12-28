import CombUnipotent.Theory.WavefrontFourierCharts

/-! # The projections onto the two isotropic summands and the middle -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

def firstAxis : Module.End ℂ V :=
  P.subtype.comp ((LinearMap.fst ℂ P _).comp hp.coordinates.symm.toLinearMap)

def middleAxis : Module.End ℂ V :=
  (middle C P).subtype.comp ((LinearMap.fst ℂ (middle C P) _).comp
    ((LinearMap.snd ℂ P _).comp hp.coordinates.symm.toLinearMap))

def lastAxis : Module.End ℂ V :=
  (opposite C P).subtype.comp ((LinearMap.snd ℂ (middle C P) _).comp
    ((LinearMap.snd ℂ P _).comp hp.coordinates.symm.toLinearMap))

theorem firstAxis_coord (u : Blocks C P) :
    firstAxis hp (hp.coordinates u) = u.1.val := by
  change (hp.coordinates.symm (hp.coordinates u)).1.val = _
  rw [LinearEquiv.symm_apply_apply]

theorem middleAxis_coord (u : Blocks C P) :
    middleAxis hp (hp.coordinates u) = u.2.1.val := by
  change (hp.coordinates.symm (hp.coordinates u)).2.1.val = _
  rw [LinearEquiv.symm_apply_apply]

theorem lastAxis_coord (u : Blocks C P) :
    lastAxis hp (hp.coordinates u) = u.2.2.val := by
  change (hp.coordinates.symm (hp.coordinates u)).2.2.val = _
  rw [LinearEquiv.symm_apply_apply]

theorem axes_sum (v : V) : firstAxis hp v + (middleAxis hp v + lastAxis hp v) = v :=
  hp.coordinates.apply_symm_apply v

theorem firstAxis_real : C.IsReal (firstAxis hp) := by
  intro v
  obtain ⟨u,rfl⟩ := hp.coordinates.surjective v
  rw [firstAxis_coord,(C.rebase_preserves hp.coordinates).real,firstAxis_coord,hp.wittData.action]
  rfl

theorem middleAxis_real : C.IsReal (middleAxis hp) := by
  intro v
  obtain ⟨u,rfl⟩ := hp.coordinates.surjective v
  rw [middleAxis_coord,(C.rebase_preserves hp.coordinates).real,middleAxis_coord,hp.wittData.action]
  rfl

theorem lastAxis_real : C.IsReal (lastAxis hp) := by
  intro v
  obtain ⟨u,rfl⟩ := hp.coordinates.surjective v
  rw [lastAxis_coord,(C.rebase_preserves hp.coordinates).real,lastAxis_coord,hp.wittData.action]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
