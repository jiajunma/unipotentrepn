import CombUnipotent.Theory.WavefrontColumnSamples

/-! # Each compact double average with finite kernel is bifinite -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.QuotientDual
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G}

variable [CompactSpace K] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology K]
    (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant]

theorem blend_profiles {f : G → ℂ} (hf : Continuous f) {κ : K × K → ℂ}
    (hc : Continuous κ) (hκ : FiniteKernel κ)
    {r : K → K × K} (hr : Continuous r) :
    FiniteProfiles (fun x k ↦ blend dk f κ (move (r k) x)) := by
  obtain ⟨D⟩ := (translate_profiles hc hκ).samples
  let b (i : D.J) (k : K) := κ (D.s i * (r k)⁻¹)
  have hb (i) : Continuous (b i) := hc.comp (continuous_const.mul hr.inv)
  refine of_samples b hb (fun i x ↦ blend dk f (D.b i) x) ?_
  intro x k
  have h : Continuous (fun z : K × K ↦ f (move z x)) :=
    hf.comp (move_continuous.comp (continuous_id.prodMk continuous_const))
  have hi (i : D.J) : Integrable (fun z ↦ D.b i z * f (move z x)) (dk.prod dk) :=
    ((D.cont i).mul h).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = (∫ z, κ (z * (r k)⁻¹) * f (move z x) ∂dk.prod dk) := by
      rw [← integral_mul_right_eq_self (fun z ↦ κ (z * (r k)⁻¹) * f (move z x)) (r k)]
      simp only [blend,mul_inv_cancel_right,move_mul]
    _ = (∫ z, ∑ i, b i k * (D.b i z * f (move z x)) ∂dk.prod dk) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ by
        dsimp only
        rw [D.reconstruct (r k)⁻¹ z,Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by unfold b;ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ (hi i).const_mul (b i k))]
      exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

theorem blend_bifinite {f : G → ℂ} (hf : Continuous f) {κ : K × K → ℂ}
    (hc : Continuous κ) (hκ : FiniteKernel κ) :
    Bifinite K (blend dk f κ) := by
  constructor
  · simpa only [move,Subgroup.coe_inv,Subgroup.coe_one,inv_one,mul_one] using
      blend_profiles dk hf hc hκ (r := fun k ↦ (k⁻¹,1)) (continuous_inv.prodMk continuous_const)
  simpa only [move,Subgroup.coe_inv,Subgroup.coe_one,inv_inv,one_mul] using
    blend_profiles dk hf hc hκ (r := fun k ↦ (1,k⁻¹)) (continuous_const.prodMk continuous_inv)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
