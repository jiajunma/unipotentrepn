import CombUnipotent.Theory.WavefrontSheetIsolation

/-! # Positive orbital measures and local smooth tests -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

/-- The support properties of the positive Liouville measures on the
real nilpotent orbits. No statement comparing the two groups enters here. -/
structure Orbital (C : ClassicalSpace V) (zs : DualPart) where
  μ : RealClasses C zs → Measure (Chart V)
  [localFinite : ∀ z, IsFiniteMeasureOnCompacts (μ z)]
  concentrated : ∀ z, ∀ᵐ x ∂μ z, x ∈ stratum z
  positive : ∀ z, ∀ x ∈ stratum z, ∀ U ∈ 𝓝 x, 0 < μ z U

attribute [instance] Orbital.localFinite

variable (D : Orbital C zs) {f : Chart V → ℝ}

theorem Orbital.test_integrable (z : RealClasses C zs) (hf : Probe f) :
    Integrable f (D.μ z) :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

theorem Orbital.positive_test (z : RealClasses C zs) (x : Chart V)
    (hx : x ∈ stratum z) {U : Set (Chart V)} (hU : U ∈ 𝓝 x) :
    ∃ f : Chart V → ℝ, Probe f ∧ Function.support f ⊆ U ∧ 0 < ∫ y, f y ∂D.μ z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hb : Probe (b : Chart V → ℝ) := ⟨b.contDiff,b.hasCompactSupport⟩
  refine ⟨b,hb,b.support_eq.subset.trans hs,?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ b.nonneg) (D.test_integrable z hb),
    b.support_eq]
  exact D.positive z x hx _ (Metric.ball_mem_nhds _ hr)

end BMSZ.Theory.WavefrontRow.Incidence
