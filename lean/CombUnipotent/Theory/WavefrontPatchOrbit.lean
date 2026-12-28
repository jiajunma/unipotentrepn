import CombUnipotent.Theory.WavefrontStabilizerIntegral

/-! # Single-orbit coordinates and the normalization of a Liouville measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

/-- The usual integration law for a single smooth orbit in injective parameters.
The density is calculated from the actual derivative and the orbit form. -/
def LiouvilleRule (z : RealClasses C zs) (μ : Measure (Chart V)) : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) {S : Set E}, IsOpen S →
    ∀ (φ : E → Chart V), Measurable φ → Set.InjOn φ S → Set.MapsTo φ S (stratum z) →
    ∀ (w : E → ℝ), Measurable w → (∀ p ∈ S, ParamDensity C b φ p (w p)) →
    ∀ q : Chart V → ℝ≥0∞, Measurable q →
      (∫⁻ t in φ '' S, q t ∂μ) = ∫⁻ p in S, q (φ p) * ENNReal.ofReal (w p) ∂b.addHaar

abbrev ModelSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def modelBasis (d : ℕ) : Basis (Fin d) ℝ (ModelSpace d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

/-- An ordinary local parametrization of one orbit, without measure data. -/
structure OrbitPatch (z : RealClasses C zs) where
  dim : ℕ
  domain : Set (ModelSpace dim)
  open_domain : IsOpen domain
  coord : ModelSpace dim → Chart V
  measurable : Measurable coord
  injective : Set.InjOn coord domain
  image : Set.MapsTo coord domain (stratum z)
  weight : ModelSpace dim → ℝ
  measurable_weight : Measurable weight
  density : ∀ x ∈ domain, ParamDensity C (modelBasis dim) coord x (weight x)

/-- These are single-group real orbit inputs. -/
structure OrbitalCoordinates (D : Orbital C zs) : Prop where
  invariant : ∀ z, AdInvariant C (D.μ z)
  integration : ∀ z, LiouvilleRule z (D.μ z)
  patches : ∀ z : RealClasses C zs, ∀ x ∈ stratum z, ∃ p : OrbitPatch z,
    ∀ᶠ y in 𝓝 x, y ∈ stratum z → y ∈ p.coord '' p.domain

end BMSZ.Theory.WavefrontRow.Incidence.Germs
