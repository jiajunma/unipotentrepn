import CombUnipotent.Analysis.IntegralCycleFamilyParabolicSaturation

/-! # The classical parabolic support statement on the actual row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {k : Cases s xs} {F : ClassicalGroup.Family A U R s xs q} (u : F.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y]
  {π : A.G →* (X →L[ℂ] X)} {d : A.CoverData}
  {L : Layers A.V X} {M : Layers U.V Y} {ys : DualPart} {v : MarkedCycle}

/-- The usual associated variety inclusion for scalar parabolic
induction at the fixed split flag. Both filtrations are actual. -/
def classical_support (L : Layers A.V X) (M : Layers U.V Y) : Prop :=
  matrices (A := U) M ⊆ @closure _ (Zariski.topology (Module.End ℂ U.V))
    (saturation (flag u) (middle_equiv u) (matrices (A := A) L))

theorem middle_skew {T : Module.End ℂ A.V} (h : T ∈ A.space.g) :
    (middle_equiv u).conj T ∈ (flag u).adapted.space.g := by
  intro x y
  obtain ⟨x,rfl⟩ := (middle_equiv u).surjective x
  obtain ⟨y,rfl⟩ := (middle_equiv u).surjective y
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,middle_form,middle_form]
  exact h x y

/-- Even the smaller components of the actual source support consist
of skew nilpotents on the identified middle quotient. -/
theorem middle_support (ha : (assignment d ys).has π v)
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π L) :
    ∀ T ∈ matrices (A := A) L, (middle_equiv u).conj T ∈ (flag u).adapted.space.g ∧
      IsNilpotent T := by
  intro T hT
  have hs := supported_in_p (d := d) f hT
  have hr := bounded_source d ha f T hT ys.length
  rw [List.drop_length,List.sum_nil,Nat.le_zero] at hr
  exact ⟨middle_skew u hs.1,ys.length,LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp hr)⟩

/-- The standard inclusion is equivalent to the input of the rank
calculation at a preceding row. No support assumption on the lift of
the current row enters the equivalence. -/
theorem classical_support_iff (ha : (assignment d ys).has π v)
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π L) :
    classical_support u L M ↔ parabolic_support (A := A) (U := U) (finrank ℂ u.split.flag) L M := by
  rw [classical_support,parabolic_support,saturation_eq _ _ _ (middle_support u ha f)]

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
