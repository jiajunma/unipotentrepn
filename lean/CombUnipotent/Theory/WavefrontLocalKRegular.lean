import CombUnipotent.Theory.WavefrontLocalKJacobian

/-! # Measurable choice of the projected velocity on the regular domain -/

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
  {k : realRadical C P → C.compactGroup}
  (hg : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t)))
  (h₀ : k 0 = 1)
  (hd : ∀ v, fderiv ℝ (fun t ↦ compactMatrix (k t)) 0 v = compactLift C P v)

def linearVelocity (C : ClassicalSpace V) (P : Submodule ℂ V) : FlagVelocity C P where
  lift := (compactLift C P).codRestrict _ compactLift_real
  quotient := LinearEquiv.refl ℝ _
  correction z := by
    change compactLift C P z - compactLift C P z ∈ parabolicLie C P
    rw [sub_self]
    exact Submodule.zero_mem _

def regularVelocity (x : realRadical C P) (hx : projectedDet hp k x ≠ 0) :
    FlagVelocity C P where
  lift := (compactDifferential k x).toLinearMap.codRestrict _ (compactDifferential_real hg x)
  quotient := LinearMap.equivOfDetNeZero (projectedVelocity hp k x).toLinearMap hx
  correction v := flagProjection_correction hp (compactDifferential_real hg x v)

def sectionVelocity (x : realRadical C P) : FlagVelocity C P :=
  if h : projectedDet hp k x ≠ 0 then regularVelocity hp hg x h else linearVelocity C P

theorem sectionVelocity_at (x : realRadical C P) (hx : projectedDet hp k x ≠ 0) :
    (sectionVelocity hp hg x).At k x := by
  rw [sectionVelocity,dite_eq_left hx]
  exact ⟨hg.differentiable one_ne_zero x,compactDifferential_at x⟩

theorem sectionVelocity_jacobian (x : realRadical C P) (hx : projectedDet hp k x ≠ 0) :
    (sectionVelocity hp hg x).jacobian = |projectedDet hp k x| := by
  rw [sectionVelocity,dite_eq_left hx]
  rfl

theorem sectionVelocity_measurable :
    Measurable (fun x ↦ (sectionVelocity hp hg x).jacobian) := by
  have he : (fun x ↦ (sectionVelocity hp hg x).jacobian) =
      {x | projectedDet hp k x ≠ 0}.piecewise (fun x ↦ |projectedDet hp k x|)
        (fun _ ↦ (linearVelocity C P).jacobian) := by
    ext1 x
    by_cases h : projectedDet hp k x ≠ 0
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      exact sectionVelocity_jacobian hp hg x h
    rw [Set.piecewise_eq_of_notMem _ _ _ h,sectionVelocity,dite_eq_right h]
  rw [he]
  have hc := projectedDet_continuous hp hg
  exact hc.abs.measurable.piecewise (isOpen_ne_fun hc continuous_const).measurableSet
    measurable_const

end BMSZ.Theory.WavefrontRow.Incidence.Germs
