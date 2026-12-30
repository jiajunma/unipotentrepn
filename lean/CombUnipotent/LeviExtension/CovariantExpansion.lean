import CombUnipotent.LeviExtension.TranslateExpansion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # A relation with coefficients vanishing on the full zero set -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V} {s : Cover G Q}

/-- Substitute the left-translate formula for every constant in the
expansion through values. Each coefficient vanishes at every zero of
the original function. -/
theorem covariant_expansion (hs : ClassicalCover s) {x : G → U}
    (hx : x ∈ regular (CoverRing.ring s) U) :
    ∃ (ι : Type) (T : Finset ι) (t : ι → G) (b : ι → G → ℂ),
      (∀ i, b i ∈ CoverRing.ring s) ∧ (∀ g, x g = 0 → ∀ i, b i g = 0) ∧
      ∀ g, x g = ∑ i ∈ T, b i g • x (t i * g) := by
  obtain ⟨n, a, c, hc, hz, h⟩ := value_expansion hx
  choose m u d hd he using fun i ↦ translate_expansion hs (a i) hx
  let ι := Σ i : Fin n, Fin (m i)
  let b : ι → G → ℂ := fun i ↦ c i.1 * d i.1 i.2
  refine ⟨ι, Finset.univ, fun i ↦ u i.1 i.2, b,
    fun i ↦ (CoverRing.ring s).mul_mem (hc _) (hd _ _), ?_, ?_⟩
  · intro g hg i
    change c i.1 g * d i.1 i.2 g = 0
    rw [hz g hg, zero_mul]
  · intro g
    rw [h g, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he i g, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_smul (c i g) (d i j g) _

end BMSZ.Theory.LeviExtension.CompactBase
