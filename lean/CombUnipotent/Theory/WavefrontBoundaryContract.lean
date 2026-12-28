import CombUnipotent.Theory.WavefrontBoundaryFinite

/-! # A geometric estimate for compact sets under repeated contraction -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ENNReal

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] {μ : Measure E}

structure Contracting (μ : Measure E) (f : E → E) (D : Set E) (c : ℝ≥0∞) : Prop where
  small : c < 1
  stable : Set.MapsTo f D D
  cont : ContinuousOn f D
  bound : ∀ K ⊆ D, IsCompact K → μ (f '' K) ≤ c * μ K

variable {f : E → E} {D K : Set E} {c : ℝ≥0∞}

theorem Contracting.iterate (h : Contracting μ f D c) (hs : K ⊆ D) (hk : IsCompact K)
    (n : ℕ) : (f^[n] '' K) ⊆ D ∧ IsCompact (f^[n] '' K) ∧
      μ (f^[n] '' K) ≤ c ^ n * μ K := by
  induction n with
  | zero => simp [hs,hk]
  | succ n ih =>
    rw [Function.iterate_succ',Set.image_comp,pow_succ',mul_assoc]
    exact ⟨(h.stable.mono_left ih.1).image_subset,
      ih.2.1.image_of_continuousOn (h.cont.mono ih.1),
      (h.bound _ ih.1 ih.2.1).trans (mul_le_mul_right ih.2.2 c)⟩

theorem Contracting.orbit_bound (h : Contracting μ f D c) (hs : K ⊆ D) (hk : IsCompact K) :
    μ (⋃ n : ℕ, f^[n] '' K) ≤ (1-c)⁻¹ * μ K := by
  refine (measure_iUnion_le _).trans ?_
  rw [← ENNReal.tsum_geometric,← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun n ↦ (h.iterate hs hk n).2.2

theorem Contracting.finiteAt (h : Contracting μ f D c) (hs : K ⊆ D) (hk : IsCompact K)
    (hK : ∀ y ∈ K, FiniteAt μ y) {O U : Set E} (ho : ∀ᵐ x ∂μ, x ∈ O)
    {x : E} (hu : U ∈ 𝓝 x) (hc : U ∩ O ⊆ ⋃ n : ℕ, f^[n] '' K) :
    FiniteAt μ x := by
  have h₁ : μ U ≤ μ (⋃ n : ℕ, f^[n] '' K) :=
    measure_mono_ae (ho.mono fun _ hy hu' ↦ hc ⟨hu',hy⟩)
  refine ⟨U,hu,lt_of_le_of_lt (h₁.trans (h.orbit_bound hs hk)) ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt h.small))
    (compact_finite_of_finiteAt hk hK)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
