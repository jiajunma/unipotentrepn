import CombUnipotent.Analysis.WeakRegular
import CombUnipotent.Analysis.SphericalMatrix
import CombUnipotent.Analysis.RegularPacketSmooth
import CombUnipotent.Analysis.Reproduce

/-! # Simultaneous approximation with a spherical majorant -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] {Ξ : G → ℝ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {r : ℕ}

omit [BorelSpace G] [MeasurableSpace G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [BorelSpace K] [MeasurableSpace K] in
theorem compact_coset (K : Subgroup G) [CompactSpace K] (g : G) :
    IsCompact (Set.range fun p : K × K ↦ (p.1:G)⁻¹ * g * p.2) :=
  isCompact_range (by fun_prop)

/-- Fix the smoothing kernels before choosing the approximating sequence.
This gives a bound independent of the multiplicity. -/
theorem WeakRegular.approx_kernel (hw : WeakRegular dg τ) (X : XiFormula dk Ξ)
    (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (v : Fin r → Q) (κ : Fin r → C(K,ℂ)) :
    ∃ R : ℕ → Packet G r,
      (∀ i j g, Tendsto (fun n ↦ (R n).entry dg i j g) atTop
        (𝓝 (kAverage dk (κ i) (κ j) (coeff τ (v i) (v j)) g))) ∧
      (∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ n g, ‖(R n).entry dg i j g‖ ≤ B * Ξ g) := by
  obtain ⟨R,hR,hU⟩ := hw.packets v
  refine ⟨fun n ↦ (R n).smooth dk κ, fun i j g ↦ ?_, fun i j ↦ ?_⟩
  · have hc : Continuous (coeff τ (v i) (v j)) :=
      continuous_const.inner (hτ (v j))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖κ i‖ * ‖κ j‖)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hU _ (compact_coset K g)] with n hn
    rw [Packet.entry_smooth,kAverage_sub dk _ _ ((R n).entry_continuous dg i j) hc]
    exact kAverage_le _ _ fun k l ↦ hn i j _ ⟨(k,l),rfl⟩
  · let b (i : Fin r) := ‖coeff τ (v i) (v i) 1‖ + 1
    have hb (n i) : (R n).energy dg i ≤ b i := by
      have he := hR n i
      rw [← (R n).energy_eq,Complex.norm_real,Real.norm_of_nonneg ((R n).energy_nonneg dg i)]
        at he
      exact he
    refine ⟨‖κ i‖ * ‖κ j‖ * ((b i + b j)/2), by unfold b; positivity, fun n g ↦ ?_⟩
    exact (X.matrix dg (R n) κ i j g).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (add_le_add (hb n i) (hb n j)) (by norm_num))
          (by positivity)) (X.pos g).le)

variable [CompleteSpace Q] [dk.IsOpenPosMeasure]

/-- The reproducing kernels are fixed before passing to the limit.
In particular the constants do not depend on the multiplicity spaces. -/
theorem WeakRegular.approx (hw : WeakRegular dg τ) (X : XiFormula dk Ξ)
    (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (v : Fin r → Q) (hv : ∀ i, KFinite K τ (v i)) :
    ∃ R : ℕ → Packet G r,
      (∀ i j g, Tendsto (fun n ↦ (R n).entry dg i j g) atTop
        (𝓝 (coeff τ (v i) (v j) g))) ∧
      (∀ i j, ∃ B : ℝ, 0 ≤ B ∧ ∀ n g, ‖(R n).entry dg i j g‖ ≤ B * Ξ g) := by
  obtain ⟨κ,hκ⟩ := reproduce τ hτ dk v hv
  obtain ⟨R,hR,hB⟩ := hw.approx_kernel X hτ v κ
  refine ⟨R,fun i j g ↦ ?_,hB⟩
  rw [coeff_smoothK dk _ _ hτ (hκ i) (hκ j) g]
  exact hR i j g

end BMSZ.Analysis.Positive
