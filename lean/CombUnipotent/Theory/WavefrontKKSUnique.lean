import CombUnipotent.Theory.WavefrontKKSLaw

/-! # Uniqueness on the orbit and independence of all chart choices -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem LiouvilleRule.unique {z : RealClasses C zs} {μ ν : Measure (Chart V)}
    (hμ : LiouvilleRule z μ) (hν : LiouvilleRule z ν)
    (hm : ∀ᵐ x ∂μ, x ∈ stratum z) (hn : ∀ᵐ x ∂ν, x ∈ stratum z) : μ = ν := by
  apply measure_eq_local_images hm hn
  intro x hx
  obtain ⟨p,hp⟩ := orbit_atlas z x hx
  refine ⟨_,p.measurable_image,?_,hp⟩
  apply Measure.ext_of_lintegral
  intro q hq
  exact (hμ _ p.open_domain _ p.measurable p.injective p.image _ p.measurable_weight
    p.density q hq).trans
    (hν _ p.open_domain _ p.measurable p.injective p.image _ p.measurable_weight
      p.density q hq).symm

def kirillovMeasure (z : RealClasses C zs) : Measure (Chart V) := (kksAtlas z).measure

theorem kirillov_law (z : RealClasses C zs) : LiouvilleRule z (kirillovMeasure z) :=
  (kksAtlas z).law

theorem kirillov_concentrated (z : RealClasses C zs) :
    ∀ᵐ x ∂kirillovMeasure z, x ∈ stratum z :=
  (kksAtlas z).concentrated

theorem kirillov_positive (z : RealClasses C zs) (x : Chart V) (hx : x ∈ stratum z)
    (U : Set (Chart V)) (hu : U ∈ 𝓝 x) : 0 < kirillovMeasure z U :=
  (kksAtlas z).positive x hx U hu

theorem kirillov_invariant (z : RealClasses C zs) : AdInvariant C (kirillovMeasure z) :=
  LiouvilleRule.invariant (kirillov_law z) (kirillov_concentrated z) (orbit_atlas z)

theorem kirillov_unique (z : RealClasses C zs) {μ : Measure (Chart V)}
    (hμ : LiouvilleRule z μ) (hm : ∀ᵐ x ∂μ, x ∈ stratum z) : μ = kirillovMeasure z :=
  hμ.unique (kirillov_law z) hm (kirillov_concentrated z)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
