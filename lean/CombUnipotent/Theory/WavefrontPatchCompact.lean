import CombUnipotent.Theory.WavefrontPatchOrbit

/-! # A local section and quotient Haar coordinates for the compact group -/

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

def flagOf (P : Submodule ℂ V) (g : C.compactGroup) : Submodule ℂ V :=
  P.map g.val.toLinearMap

/-- Local coordinates on the compact orbit of the inducing subspace.
The logarithmic derivative is projected modulo the parabolic by FlagVelocity. -/
structure CompactPatch (C : ClassicalSpace V) (P : Submodule ℂ V) (c : ℝ≥0) where
  region : Set (Submodule ℂ V)
  open_region : IsOpen region
  domain : Set (realRadical C P)
  open_domain : IsOpen domain
  rep : realRadical C P → C.compactGroup
  measurable : Measurable rep
  velocity : realRadical C P → FlagVelocity C P
  differential : ∀ z ∈ domain, (velocity z).At rep z
  measurable_jacobian : Measurable (fun z ↦ (velocity z).jacobian)
  flag : ∀ z ∈ domain, flagOf P (rep z) ∈ region
  injective : Set.InjOn (fun z ↦ flagOf P (rep z)) domain
  cover : ∀ g : C.compactGroup, flagOf P g ∈ region →
    ∃ z ∈ domain, flagOf P (rep z) = flagOf P g
  local_section : ∀ z ∈ domain, ∀ W ∈ 𝓝 (rep z), ∃ B ∈ 𝓝 (flagOf P (rep z)),
    ∀ t ∈ domain, flagOf P (rep t) ∈ B → rep t ∈ W
  quotient : ∀ I : C.compactGroup → ℝ≥0∞, Measurable I →
    (∀ k l, flagOf P k = flagOf P l → I k = I l) →
    (∫⁻ k in {k | flagOf P k ∈ region}, I k ∂compactHaar C) =
      ∫⁻ z in domain, I (rep z) * ENNReal.ofReal (c * (velocity z).jacobian)
        ∂radicalLebesgue C P

/-- Classical compact transitivity and local quotient coordinates, at a fixed scale. -/
structure CompactCoordinates (C : ClassicalSpace V) (P : Submodule ℂ V) (c : ℝ≥0) : Prop where
  transitive : ∀ g : C.realGroup, ∃ k : C.compactGroup, flagOf P k = P.map g.val.toLinearMap
  patches : ∀ k : C.compactGroup, ∀ A ∈ 𝓝 (flagOf P k),
    ∃ p : CompactPatch C P c, flagOf P k ∈ p.region ∧ p.region ⊆ A

end BMSZ.Theory.WavefrontRow.Incidence.Germs
