import CombUnipotent.Analysis.SphericalCost
import CombUnipotent.Analysis.RegularPacketProof
import CombUnipotent.Analysis.RegularSmoothCoeff

/-! # Spherical estimates on finite matrices, independent of multiplicity -/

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

omit [BorelSpace K] [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [BorelSpace G] [MeasurableSpace G] in
theorem kAverage_le (κ κ' : C(K,ℂ)) {f : G → ℂ} {g : G} {ε : ℝ}
    (h : ∀ k l : K, ‖f ((k:G)⁻¹ * g * l)‖ ≤ ε) :
    ‖kAverage dk κ κ' f g‖ ≤ ‖κ‖ * ‖κ'‖ * ε := by
  have h₁ (k l : K) :
      ‖star (κ k) * κ' l * f ((k:G)⁻¹ * g * l)‖ ≤ ‖κ‖ * ‖κ'‖ * ε := by
    rw [norm_mul,norm_mul,norm_star]
    exact mul_le_mul (mul_le_mul (κ.norm_coe_le_norm _) (κ'.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)) (h k l)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h₂ {u : K → ℂ} {a : ℝ} (hu : ∀ k, ‖u k‖ ≤ a) : ‖∫ k, u k ∂dk‖ ≤ a := by
    simpa using norm_integral_le_of_norm_le (integrable_const a) (ae_of_all dk hu)
  exact h₂ (fun k ↦ h₂ (h₁ k))

theorem XiFormula.matrix (X : XiFormula dk Ξ) (dg : Measure G) [dg.IsHaarMeasure]
    (R : Packet G r) (κ : Fin r → C(K,ℂ)) (i j : Fin r) (g : G) :
    ‖∑ a, regCoeff dg (smoothK dk (κ i) (R.f a i)) (smoothK dk (κ j) (R.f a j)) g‖ ≤
      ‖κ i‖ * ‖κ j‖ * ((R.energy dg i + R.energy dg j)/2) * Ξ g := by
  refine (norm_sum_le _ _).trans ?_
  simp only [Packet.energy, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [regCoeff_smoothK dg dk (κ i) (κ j) (R.good a i).1 (R.good a i).2
    (R.good a j).1 (R.good a j).2]
  exact X.average dg (R.good a i) (R.good a j) (κ i) (κ j) g

end BMSZ.Analysis.Positive
