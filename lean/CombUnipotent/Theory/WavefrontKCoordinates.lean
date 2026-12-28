import CombUnipotent.Theory.WavefrontKHaar
import CombUnipotent.Theory.WavefrontLocalKConstruct
import CombUnipotent.Theory.WavefrontExponentialOrbit
import CombUnipotent.Theory.WavefrontKKSRegistered

/-! # The compact normalization in the two single-group limits -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

theorem compact_coordinates (hp : Isotropic C P) :
    ∃ c : ℝ≥0, 0 < c ∧ CompactCoordinates C P c := by
  obtain ⟨p⟩ := compact_domain hp
  exact p.coordinates hp

/-- Fix the scale using probability Haar, independently of both characters. -/
def quotientScale (hp : Isotropic C P) : ℝ≥0 := (compact_coordinates hp).choose

theorem quotientScale_pos (hp : Isotropic C P) : 0 < quotientScale hp :=
  (compact_coordinates hp).choose_spec.1

instance quotientScale_neZero (hp : Isotropic C P) : NeZero (quotientScale hp) :=
  ⟨(quotientScale_pos hp).ne'⟩

theorem compact_at_scale (hp : Isotropic C P) : CompactCoordinates C P (quotientScale hp) :=
  (compact_coordinates hp).choose_spec.2

namespace ScopedCharacter
variable (R : ScopedCharacter)

/-- The ordinary exponential charts and separate character limits.
Neither a flag chart nor a comparison of induced orbit measures is supplied. -/
structure SingleLimits where
  a : ℕ
  η : Measure (realBlocks R.J.hp)
  [levi : η.IsAddHaarMeasure]
  A : Tests R.J.C R.p.source
  B : Tests R.J.C R.p.target
  left : ∀ z : RealClasses R.J.hp.adapted.space R.J.xs,
    IsFiniteMeasureOnCompacts (kirillovMeasure z)
  right : ∀ z : RealClasses R.J.C (induceComplex R.J.s (finrank ℂ R.J.P) R.J.xs),
    IsFiniteMeasureOnCompacts (kirillovMeasure z)
  coordinate : Coordinates R.J.hp (R.verticalMeasureOf (quotientScale R.J.hp)) R.p A B
  source : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
    Asymptotic A (R.π e) a (ambientHaar η) (middlePoint R.J.hp)
      (kirillovOrbital _ _ left) (R.J.source.wf (R.J.restriction e))
  target : ∀ e, R.J.restriction e ∈ R.J.source.bounded →
    Asymptotic B (R.ρ e) (a + radicalDimension R.J.C R.J.P)
      (ambientHaar (normalizedHaar R.J.hp η (R.radicalMeasure (quotientScale R.J.hp))
        (radical_frequency R.J.C R.J.P).choose)) id
        (kirillovOrbital _ _ right) (R.J.target.wf (R.J.normalized e))

attribute [local instance] SingleLimits.levi

theorem matched_of_single (hk : 0 < finrank ℂ R.J.P)
    (hd : finrank ℂ (middle R.J.C R.J.P) = R.J.xs.sum)
    (hb : second R.J.xs ≤ finrank ℂ R.J.P) (d : SingleLimits R) : R.Matched :=
  R.matched_of_kirillov hk hd hb _ (compact_at_scale R.J.hp) d.left d.right
    d.a d.η d.coordinate d.source d.target

end ScopedCharacter
end BMSZ.Theory.WavefrontRow.Incidence.Germs
