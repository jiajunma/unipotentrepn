import CombUnipotent.Theory.WavefrontExponentialParameters

/-! # All the ordinary orbit charts follow from real matrix geometry -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem orbit_atlas (z : RealClasses C zs) (x : Chart V) (hx : x ∈ stratum z) :
    ∃ p : OrbitPatch z, ∀ᶠ y in 𝓝 x, y ∈ stratum z → y ∈ p.coord '' p.domain := by
  obtain ⟨X,rfl⟩ := chart.surjective x
  let d := finrank ℝ (orbitTangent C X)
  have he : finrank ℝ (ModelSpace d) = d := by simp [ModelSpace]
  exact orbit_patch_exists hx (ContinuousLinearEquiv.ofFinrankEq he)

theorem OrbitalCoordinates.of_liouville {D : Orbital C zs}
    (h : ∀ z, LiouvilleRule z (D.μ z)) : OrbitalCoordinates D :=
  OrbitalCoordinates.of_patches h orbit_atlas

end BMSZ.Theory.WavefrontRow.Incidence.Germs
