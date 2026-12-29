import CombUnipotent.Analysis.NativeRallisDilationEstimate
import CombUnipotent.Analysis.OpenCellFrechetSpace

/-! # Lifting the compact averages from pointwise translates -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] (dk : Measure K) [IsFiniteMeasure dk]
  [dk.IsInvInvariant] [dk.IsMulRightInvariant]

def move (v : C(K,ℂ)) (k : K) : C(K,ℂ) :=
  ⟨fun z ↦ v (z*k⁻¹),by fun_prop⟩

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
theorem move_continuous (v : C(K,ℂ)) : Continuous (move v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : K × K ↦ v (p.2*p.1⁻¹))
  fun_prop

omit [dk.IsInvInvariant] [dk.IsMulRightInvariant] in
theorem compact_integrable (v f : C(K,ℂ)) :
    Integrable (fun k ↦ f k • move v k) dk :=
  (f.continuous.smul (move_continuous v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_move (v f : C(K,ℂ)) :
    convolve dk v f = ∫ k, f k • move v k ∂dk := by
  ext z
  rw [convolve_apply,ContinuousMap.integral_apply (compact_integrable dk v f)]
  change _ = ∫ k, f k * v (z*k⁻¹) ∂dk
  rw [← integral_mul_right_eq_self (fun k ↦ f k * v (z*k⁻¹)) z,
    ← integral_inv_eq_self (fun k ↦ f (k*z) * v (z*(k*z)⁻¹)) dk]
  apply integral_congr_ae
  filter_upwards with k
  rw [mul_inv_rev,inv_inv,mul_inv_cancel_left,mul_comm]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]
  [FirstCountableTopology X] [T2Space X] {v : C(K,ℂ)}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [SeparatingDual ℂ W]
  {L : X →L[ℂ] W} {j : C(K,ℂ) →L[ℂ] W} {y : K → X}

theorem lift_move (hc : Continuous y) (he : ∀ k, L (y k) = j (move v k)) (f : C(K,ℂ)) :
    ∃ z, L z = j (convolve dk v f) ∧ ∀ p : Seminorm ℂ X, Continuous p →
      p z ≤ ∫ k, ‖f k‖ * p (y k) ∂dk := by
  have : (uniformity X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have h := Frechet.SummableIn.of_compact (μ := dk) (v := fun k ↦ f k • y k) (f.continuous.smul hc)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨h.integral,?_,?_⟩
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro T
    rw [integral_move]
    change (T.comp L) h.integral = (T.comp j) _
    rw [(h.represents _).2,← (T.comp j).integral_comp_comm (compact_integrable dk v f)]
    apply integral_congr_ae
    filter_upwards with k
    simp only [ContinuousLinearMap.comp_apply,map_smul,he]
  intro p hp
  simpa only [map_smul_eq_mul] using h.integral_le hp

end BMSZ.Analysis.StarExact.Dilation
