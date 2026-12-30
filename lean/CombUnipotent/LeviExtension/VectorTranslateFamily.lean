import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.ScalarTranslateFamily

/-! # Regularity of a moving translate with arbitrary vector values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}

/-- Let the parameter of a left translate vary contravariantly. The
result is regular as a function with values in the full function space. -/
theorem vector_translate_family (hs : ClassicalCover s) (a : G) {x : G → U}
    (hx : x ∈ regular (CoverRing.ring s) U) :
    (fun g k ↦ x (a * g⁻¹ * k)) ∈ regular (CoverRing.ring s) (G → U) := by
  suffices ∀ b : CoverRing.ring s,
      (fun g k ↦ b.val (a * g⁻¹ * k) • x (a * g⁻¹ * k)) ∈
        regular (CoverRing.ring s) (G → U) by
    simpa only [OneMemClass.coe_one, Pi.one_apply, one_smul] using this 1
  unfold regular at hx
  induction hx using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    intro b
    let L : (G → ℂ) →ₗ[ℂ] (G → U) :=
      LinearMap.pi fun k ↦ (LinearMap.proj k).smulRight u
    exact regular_post (scalar_translate_family hs a b.prop) L
  | zero =>
    intro b
    simp only [Pi.zero_apply, smul_zero]
    exact (regular (CoverRing.ring s) (G → U)).zero_mem
  | add f g _ _ hf hg =>
    intro b
    simp only [Pi.add_apply, smul_add]
    exact (regular (CoverRing.ring s) (G → U)).add_mem (hf b) (hg b)
  | smul c f _ hf =>
    intro b
    change (fun g k ↦ b.val (a * g⁻¹ * k) •
      c.val (a * g⁻¹ * k) • f (a * g⁻¹ * k)) ∈ _
    simp only [smul_smul]
    exact hf (b*c)

end BMSZ.Theory.LeviExtension.CompactBase
