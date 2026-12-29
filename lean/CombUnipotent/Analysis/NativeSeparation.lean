import CombUnipotent.Analysis.NativeCategory
import CombUnipotent.Analysis.IntegralFockConvolve

/-!
# Separation of algebraic compact finite submodules

The submodule need not be closed in the ambient Fréchet space.
Interpolate an algebraic functional on the finite range of a compact
convolution. On every compact finite vector the convolution takes
values in its algebraic orbit span.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open MeasureTheory QuotientDual StarExact StarExact.Decay Moment
open Moment.OrbitFibre.Covariants

variable {G K E Y : Type} [Group G] [Group K]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (Y →L[ℂ] Y)} {J : Pairing E Y}
  {i : K →* G} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [CompactSpace K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsInvInvariant] [dk.IsOpenPosMeasure]
  [PolynormableSpace ℂ E] [T2Space E] [SeparatingDual ℂ Y]

theorem algebraic_separation (b : QuotientDual.Paired π σ J) (hm : Admissible dk i π)
    (hπ : ∀ x, Continuous fun k ↦ π (i k) x)
    (hσ : ∀ y, Continuous fun k ↦ σ (i k)⁻¹ y)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) σ {κ | Continuous κ})
    (M : Submodule ℂ E) (hf : M ≤ finiteSpace i π)
    (hs : ∀ k x, x ∈ M → π (i k) x ∈ M)
    {x : E} (hx : x ∈ finiteSpace i π) (hn : x ∉ M) :
    ∃ y ∈ finiteSpace i σ, (∀ u ∈ M, J u y = 0) ∧ J x y ≠ 0 := by
  have := separating (X := E)
  obtain ⟨κ, hc, hκ, he⟩ := finite_reproduced dk i π x (hπ x) hx
  obtain ⟨S, hS, av⟩ := hm (fun k ↦ κ k⁻¹) (hc.comp continuous_inv) (inverse_kernel hκ)
  obtain ⟨L, hL, hnL⟩ : ∃ L ∈ M.dualAnnihilator, L x ≠ 0 := by
    by_contra! hh
    exact hn ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff M x).mp hh)
  obtain ⟨z, hz⟩ := b.interpolate S L
  obtain ⟨y, hy, hy'⟩ := orbit_of_average hσ ha hc hκ z
  let T : E →L[ℂ] ℂ := ⟨J.flip z, b.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hp (u) : J u y = ∫ k, κ k * T (π (i k) u) ∂dk := by
    let U : Y →L[ℂ] ℂ := ⟨J u, b.continuous.comp (continuous_const.prodMk continuous_id)⟩
    change U y = _
    rw [hy']
    apply integral_congr_ae
    filter_upwards with k
    change κ k * J u (σ (i k)⁻¹ z) = κ k * J (π (i k) u) z
    rw [b.adjoint, inv_inv]
  refine ⟨y, hy, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, hv'⟩ := av u
    let W := Submodule.span ℂ (Set.range fun k ↦ π (i k) u)
    have : FiniteDimensional ℂ W := hf hu
    have hw : v ∈ W := by
      apply test_mem
      intro P hP
      rw [hv']
      have h₀ (k : K) : P (π (i k)⁻¹ u) = 0 := by
        rw [← map_inv]
        exact hP _ (Submodule.subset_span (Set.mem_range_self _))
      simp only [h₀, mul_zero, integral_zero]
    have hwM : W ≤ M := Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact hs _ _ hu)
    rw [hp, ← integral_inv_eq_self (fun k ↦ κ k * T (π (i k) u)) dk]
    simp only [map_inv]
    rw [← hv' T]
    exact (hz _ hv).trans ((M.mem_dualAnnihilator _).mp hL _ (hwM hw))
  · rw [hp, ← he T]
    have hxs : x ∈ S := by
      obtain ⟨v, hv, hv'⟩ := av x
      have hvx : v = x := by
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
        intro P
        rw [hv', he P, ← integral_inv_eq_self (fun k ↦ κ k * P (π (i k) x)) dk]
        simp only [map_inv]
      exact hvx ▸ hv
    exact (hz x hxs).trans_ne hnL

end BMSZ.Analysis.SectionTen.HarishChandra
