import CombUnipotent.Analysis.NativeRallisDilationBlock

/-! # A uniform first order bound in compact plane coordinates -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact ContinuousLinearMap
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (e : (X × X) ≃L[ℝ] W)
variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {T : K →* (W →L[ℝ] W)} {S : Subgroup K}
open Cayley

def Regular (S : Subgroup K) (δ : K → ℝ) : Prop :=
  ConnectedAtOne K ∧ Continuous δ ∧ (∀ k, 0 ≤ δ k) ∧
    ∃ D : Finset (ℝ → K), (∀ d ∈ D, Direction d) ∧
      ∀ (χ : S → ℂ) (b : C(K,ℂ)), b ∈ Extension.smooth {d | Direction d} →
        Covariant (fun m : S ↦ χ m⁻¹) b → b 1 = 1 →
          ∃ A : ℝ, 0 ≤ A ∧ Variation χ D b δ A

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ X] [T1Space K]
  (V : Submodule ℝ (W →L[ℝ] W))

theorem regular (hT : Continuous T) (hk : {k | T k = 1}.Finite)
    (hr : ∀ᶠ k in 𝓝 (1:K), read (T k) ∈ V)
    (hi : ∀ᶠ x : V in 𝓝 0, chart x.val ∈ Set.range T)
    (he : ∀ k, k ∈ S ↔ offBlock e (T k) = 0)
    (hw : ∃ u : V → K, Extension.Product {d | Direction d} u ∧
      Nonempty (Extension.MatrixFrame T u)) :
    Regular S (fun k ↦ ‖offBlock e (T k⁻¹)‖) := by
  obtain ⟨u,hu,⟨G⟩⟩ := hw
  obtain ⟨D,C,hC,hD,hm⟩ := matrix_bound hu G hT
  have ht := displacement hT hk hr (stable_cayley e V) hi he (off_bound e hT he)
  refine ⟨connected hu G hT,((offBlock e).continuous.comp (hT.comp continuous_inv)).norm,
    fun _ ↦ norm_nonneg _,D,hD,fun χ b h hb hb₀ ↦ ?_⟩
  obtain ⟨a,ha⟩ := initial hD (h 1) hb
  exact ht.variation (fun _ ↦ norm_nonneg _) hT hC hm ha.slope (by
    intro m
    simpa only [mul_one,hb₀] using hb m 1)

end BMSZ.Analysis.StarExact.Dilation
