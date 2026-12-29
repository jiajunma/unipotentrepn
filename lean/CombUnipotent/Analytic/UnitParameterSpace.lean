import CombUnipotent.Analytic.UnitGerms
import CombUnipotent.Analytic.UnitExponentialChart
import CombUnipotent.Analytic.UnitPeriods

/-! # The exceptional parameters and the topology of the open unit group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem regular_spectrum_finite {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [FiniteDimensional ℂ R] (x : R) :
    (spectrum ℂ x).Finite := by
  rw [← regular_spectrum x]
  exact Module.End.finite_spectrum (Algebra.lmul ℂ R x)

theorem singular_parameters_finite {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [FiniteDimensional ℂ R] (x : R)
    (hs : ∀ z : ℂ, z ≠ 0 → (z ∈ singularParameters x ↔ z⁻¹ ∈ spectrum ℂ x)) :
    (singularParameters x).Finite := by
  have hfin : (spectrum ℂ x).Finite := by
    rw [← regular_spectrum x]
    exact Module.End.finite_spectrum _
  have hsub : singularParameters x ⊆ (fun z : ℂ => z⁻¹) '' spectrum ℂ x := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro hz0
      subst z
      simpa [singularParameters] using hz
    have hmem : z⁻¹ ∈ spectrum ℂ x := (hs z hz0).mp hz
    exact ⟨z⁻¹, hmem, by simp⟩
  exact (hfin.image (fun z : ℂ => z⁻¹)).subset hsub

theorem unit_space_from_lines {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (hj : ∀ u : Rˣ, JoinedIn {y : R | IsUnit y} 1 (u : R)) :
    PathConnectedSpace Rˣ := by
  rw [pathConnectedSpace_iff_univ,
    Units.isOpenEmbedding_val.isInducing.isPathConnected_iff, Set.image_univ]
  change IsPathConnected {y : R | IsUnit y}
  refine ⟨1, isUnit_one, ?_⟩
  rintro y ⟨u, rfl⟩
  exact hj u

theorem extension_composite_germ {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) {T : Type*}
    [NormedRing T] [NormedAlgebra ℂ T] [CompleteSpace T] (ψ : Sˣ →* Tˣ) :
    unitExtension (ψ.comp φ) =ᶠ[𝓝 1] (unitExtension ψ) ∘ (unitExtension φ) := by
  have hopen : {x : R | IsUnit x} ∈ 𝓝 (1 : R) :=
    Units.isOpen.mem_nhds isUnit_one
  filter_upwards [hopen] with x hx
  have hx' : IsUnit x := hx
  have hxu : (↑hx'.unit : R) = x := hx'.unit_spec
  rw [← hxu, Function.comp_apply]
  exact (extension_on_unit (ψ.comp φ) hx'.unit).trans
    ((extension_on_unit ψ (φ hx'.unit)).symm.trans
      (congrArg (unitExtension ψ) (extension_on_unit φ hx'.unit)).symm)

end BMSZ.Counting.Analytic
