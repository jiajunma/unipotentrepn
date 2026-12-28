import CombUnipotent.Theory.WavefrontAtlasCover

/-! # Conjugation invariance follows from the single-group integration law -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem LiouvilleRule.invariant {z : RealClasses C zs} {μ : Measure (Chart V)}
    (hμ : LiouvilleRule z μ) (hs : ∀ᵐ x ∂μ, x ∈ stratum z)
    (hp : ∀ x ∈ stratum z, ∃ p : OrbitPatch z,
      ∀ᶠ y in 𝓝 x, y ∈ stratum z → y ∈ p.coord '' p.domain) : AdInvariant C μ := by
  intro g
  obtain ⟨B,F,hB,hF,e⟩ := stratum_locally_closed z
  have hm : MeasurableSet (stratum z) := by
    rw [e]
    exact hB.measurableSet.inter hF.measurableSet
  have h : ∀ᵐ x ∂μ.map (groupConj g), x ∈ stratum z :=
    (ae_map_iff (groupConj_measurable g).aemeasurable hm).mpr
      (hs.mono fun x hx ↦ groupConj_stratum g z ⟨x,hx⟩)
  apply measure_eq_local_images h hs
  intro x hx
  obtain ⟨p,hp'⟩ := hp x hx
  exact ⟨_,p.measurable_image,p.restrict_ad hμ g,hp'⟩

theorem OrbitalCoordinates.of_patches {D : Orbital C zs}
    (h : ∀ z, LiouvilleRule z (D.μ z))
    (hp : ∀ z : RealClasses C zs, ∀ x ∈ stratum z, ∃ p : OrbitPatch z,
      ∀ᶠ y in 𝓝 x, y ∈ stratum z → y ∈ p.coord '' p.domain) :
    OrbitalCoordinates D :=
  ⟨fun z ↦ LiouvilleRule.invariant (h z) (D.concentrated z) (hp z),h,hp⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
