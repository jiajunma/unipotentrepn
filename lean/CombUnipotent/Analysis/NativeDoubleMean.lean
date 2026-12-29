import CombUnipotent.Analysis.NativeSchwarz

/-! # A compact double average of a unitary coefficient -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

theorem compactMean_cont {X Y : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : X → Y → ℝ} (h : Continuous (Function.uncurry f)) :
    Continuous (fun x ↦ ∫ y, f x y ∂μ) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ

theorem compactMean_int {Y P : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup P]
    {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → P} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

def compactPair (g : G) (s : K × K) : G := s.1 * g * s.2

def doubleMean (f : G → ℝ) (g : G) :=
  ∫ s : K × K, f (compactPair g s) ∂dk.prod dk

omit [dk.IsHaarMeasure] in
theorem doubleMean_cont {f : G → ℝ} (hf : Continuous f) : Continuous (doubleMean dk f) := by
  apply compactMean_cont
  unfold Function.uncurry compactPair
  fun_prop

variable [dk.IsInvInvariant]
theorem compactPair_identity {f : G → ℝ} (hf : Continuous f) (g : G) :
    (∫ s : K × K, ∫ t : K × K, f ((compactPair g s)⁻¹ * compactPair g t)
      ∂dk.prod dk ∂dk.prod dk) = ∫ k : K, doubleMean dk f (g⁻¹ * k * g) ∂dk := by
  let r (a k b : K) := f ((a : G) * (g⁻¹ * k * g) * b)
  have hs (s : K × K) :
      (∫ t : K × K, f ((compactPair g s)⁻¹ * compactPair g t) ∂dk.prod dk) =
        ∫ k : K, ∫ b : K, r s.2⁻¹ k b ∂dk ∂dk := by
    rw [integral_prod, ← integral_mul_left_eq_self
      (fun k : K ↦ ∫ b : K, r s.2⁻¹ k b ∂dk) s.1⁻¹]
    · apply integral_congr_ae
      filter_upwards with k
      apply integral_congr_ae
      filter_upwards with b
      simp only [r, compactPair, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
    apply compactMean_int
    unfold compactPair
    fun_prop
  simp_rw [hs]
  have ha : Continuous (fun p : K × K ↦ ∫ b, r p.1 p.2 b ∂dk) := by
    apply compactMean_cont
    unfold Function.uncurry r
    fun_prop
  have hb : Continuous (fun a ↦ ∫ k, ∫ b, r a k b ∂dk ∂dk) := compactMean_cont dk ha
  rw [integral_prod (fun p : K × K ↦ ∫ k, ∫ b, r p.2⁻¹ k b ∂dk ∂dk)
    (compactMean_int (hb.comp (continuous_snd.inv)))]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_inv_eq_self (fun a ↦ ∫ k, ∫ b, r a k b ∂dk ∂dk) dk,
    integral_integral_swap (f := fun a k ↦ ∫ b, r a k b ∂dk) (compactMean_int ha)]
  apply integral_congr_ae
  filter_upwards with k
  symm
  apply integral_prod (fun p : K × K ↦ r p.1 k p.2)
  apply compactMean_int
  unfold r
  fun_prop

end BMSZ.Analysis.Positive
