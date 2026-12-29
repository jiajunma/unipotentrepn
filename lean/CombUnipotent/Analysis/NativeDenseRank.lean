import CombUnipotent.Analysis.IntegralFockConvolve

/-! # Finite rank from a common image bound on a total set -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open MeasureTheory QuotientDual StarExact OrbitFibre.Covariants Module

variable {K G Y I : Type} [Group K] [Group G] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsMulRightInvariant] [dk.IsInvInvariant]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [PolynormableSpace ℂ Y] [T2Space Y] [BaireSpace Y] [FirstCountableTopology Y]
  {i : K →* G} {t : G →* (Y →L[ℂ] Y)}

theorem admissible_of_total (hc : ∀ y, Continuous fun k ↦ t (i k) y)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (f : I → Y)
    (hd : ∀ S : Submodule ℂ Y, (∀ j, f j ∈ S) → Dense (S : Set Y))
    (hr : ∀ κ : K → ℂ, Continuous κ → FiniteKernel κ →
      ∃ S : Submodule ℂ Y, FiniteDimensional ℂ S ∧
        ∀ j, ∃ z ∈ S, ∀ L : Y →L[ℂ] ℂ, L z = ∫ k, κ k * L (t (i k)⁻¹ (f j)) ∂dk) :
    Admissible dk i t := by
  intro κ hκ hf
  obtain ⟨S, hS, hs⟩ := hr κ hκ hf
  refine ⟨S, hS, fun y ↦ ?_⟩
  obtain ⟨u, hu⟩ := ha κ hκ y
  refine ⟨u, test_mem _ _ ?_, hu⟩
  intro L hL
  obtain ⟨T, _, hT⟩ := Decay.finite_functional (dk := dk) hc L (hκ.comp continuous_inv)
    (inverse_kernel hf)
  have hw (x) : T x = ∫ k, κ k * L (t (i k)⁻¹ x) ∂dk := by
    rw [hT]
    simpa only [Function.comp_apply, map_inv, inv_inv] using
      (integral_inv_eq_self (fun k ↦ κ k * L (t (i k)⁻¹ x)) dk)
  have ht (j) : f j ∈ T.ker := by
    obtain ⟨z, hz, he⟩ := hs j
    exact (hw _).trans ((he L).symm.trans (hL z hz))
  rw [hu, ← hw]
  exact closure_minimal (Set.Subset.refl _) T.isClosed_ker (hd T.ker ht y)

end BMSZ.Analysis.SectionTen.Moment.Fock
