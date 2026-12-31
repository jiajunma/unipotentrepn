import CombUnipotent.LeviExtension.CayleyPathCorrection
import CombUnipotent.LeviExtension.CayleyPathLift
import CombUnipotent.LeviExtension.CayleyPathSpecialize
import CombUnipotent.LeviExtension.OrbitChartEntry
import CombUnipotent.LeviExtension.OrbitChartParameter
import CombUnipotent.LeviExtension.CorrectedPathOperator

/-! # Build a time-preserving transverse Lie algebra path from the signed bracket and Cayley motion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V α : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Finite α] (C : ClassicalSpace V) (T : End ℂ V)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Build a time-preserving transverse Lie algebra path from the signed bracket and Cayley motion. -/
theorem cayley_path_section
    (ht : T ∈ C.p)
    (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ))
    (e : (↥(orbit_directions C T ⊓ C.p) × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p))
    (he : ∀ y : ↥(orbit_directions C T ⊓ C.p) × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1))
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val,x.prop.2.1⟩,0) = x)
    (N : ↥(orbit_directions C T ⊓ C.p) × ℂ → End ℂ V) (A : End ℂ V)
    (h0 : N 0 = T) (hN : near_zero e (fun y ↦ N y ∈ C.p))
    (hv : ∀ a : Option α → TrivSqZeroExt ℂ ℂ, local_point a →
      (∀ i, (a i).fst = 0) → variation e a N ((a none).snd • A)) :
    ∃ (d : ↥(orbit_directions C T ⊓ C.p) × ℂ →ₗ[ℂ] End ℂ V)
      (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)
      (D : MvPowerSeries Unit ℂ ⊗[ℂ] ↥C.g),
      (∀ y, d y ∈ C.k ∧ ⁅d y,T⁆ = y.1.val) ∧ (∀ z : ℂ, d (0,z) = 0) ∧
      r (MvPowerSeries.X none) = MvPowerSeries.X () ∧
      (origin Unit ℂ).comp r = origin (Option α) ℂ ∧
      (origin Unit ℂ).toLinearMap.rTensor ↥C.g D = 0 ∧
      (∀ i, read ((LinearMap.proj i).comp w.toLinearMap)
        ((p.comp (LinearMap.inl ℂ ↥C.g ℂ)).lTensor (MvPowerSeries Unit ℂ) D) = 0) ∧
      ∀ l : Dual ℂ (End ℂ V), rational_value e (fun i ↦ r (MvPowerSeries.X i))
        (fun y ↦ l (conjugated (motion d y) (N y) - T))
        (read l (C.g.subtype.lTensor (MvPowerSeries Unit ℂ) D)) := by
  obtain ⟨d, hd, htime⟩ := orbit_chart_parameter C T ht
  obtain ⟨j, hj⟩ := cayley_path_lift C.g
  let p' := p.comp (LinearMap.inl ℂ ↥C.g ℂ)
  have hp' : ∀ y, p' (j ⁅d y, N 0⁆) = y.1 := by
    intro y
    have hj' : j y.1.val = (⟨y.1.val, y.1.prop.2.1⟩ : C.g) := by
      simpa using LinearMap.congr_fun hj (⟨y.1.val, y.1.prop.2.1⟩ : C.g)
    rw [h0, (hd y).2, hj']
    exact hp y.1
  obtain ⟨D₀, r, hD, hrt, hro, hz, hw⟩ :=
    cayley_path_correction w e d N j p' A he hp' hv
  have hmem := orbit_chart_entry e d N C (fun y ↦ (hd y).1) hN
  refine ⟨d, r, r.toLinearMap.rTensor ↥C.g D₀, hd, htime, hrt, hro, hz, ?_, ?_⟩
  · exact hw
  · intro l
    have hspec := cayley_path_specialize e
      (fun y ↦ conjugated (motion d y) (N y) - N 0) C.g j D₀ r
      hj hmem hD l
    rw [← corrected_path_operator r D₀ C.g.subtype, h0] at hspec
    exact hspec

end BMSZ.Theory.LeviExtension.Effective
