import CombUnipotent.Theory.WavefrontPatchCompact

/-! # A compact chart at the reference flag, before normalizing the measure -/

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

/-- A compact section around the reference flag, before normalizing its Haar density. -/
structure CompactDomain (C : ClassicalSpace V) (P : Submodule ℂ V) where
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
  zero_mem : 0 ∈ domain
  rep_zero : rep 0 = 1
  smooth : ContDiff ℝ 1 (fun t ↦ compactMatrix (rep t))
  continuous_jacobian : ContinuousOn (fun z ↦ (velocity z).jacobian) domain
  parameter : ∀ z ∈ domain, ∀ W ∈ 𝓝 z, ∃ B ∈ 𝓝 (flagOf P (rep z)),
    ∀ t ∈ domain, flagOf P (rep t) ∈ B → t ∈ W
  transition : ∀ g : C.compactGroup, flagOf P g ∈ region →
    ∃ read : Chart V → realRadical C P, DifferentiableAt ℝ read (compactMatrix g) ∧
      ∀ᶠ h in 𝓝 g, read (compactMatrix h) ∈ domain ∧
        flagOf P (rep (read (compactMatrix h))) = flagOf P h

variable (p : CompactDomain C P) (c : ℝ≥0)

def CompactDomain.MeasureLaw : Prop :=
  ∀ I : C.compactGroup → ℝ≥0∞, Measurable I →
    (∀ k l, flagOf P k = flagOf P l → I k = I l) →
    (∫⁻ k in {k | flagOf P k ∈ p.region}, I k ∂compactHaar C) =
      ∫⁻ z in p.domain, I (p.rep z) * ENNReal.ofReal (c * (p.velocity z).jacobian)
        ∂radicalLebesgue C P

def CompactDomain.of_measure (h : p.MeasureLaw c) : CompactPatch C P c where
  __ := p
  quotient := h

end BMSZ.Theory.WavefrontRow.Incidence.Germs
