import CombUnipotent.Theory.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral

/-! # Continuous coefficients and their left invariant Haar inner product -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactRow
open MeasureTheory BMSZ.Theory
open scoped InnerProductSpace

theorem inverse_coefficient_continuous {G K : Type} [Group G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (X : Action G) (i : K →* G) (L : X.V →L[ℂ] ℂ)
    (h : Continuous (fun p : X.V × K ↦ X.act (i p.2) p.1)) :
    Continuous (fun p : X.V × K ↦ L (X.act (i p.2⁻¹) p.1)) := by
  exact L.continuous.comp (h.comp (continuous_fst.prodMk continuous_snd.inv))

theorem coefficient_map_exists {G K : Type} [Group G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (X : Action G) (i : K →* G) (L : X.V →L[ℂ] ℂ)
    (h : Continuous (fun p : X.V × K ↦ L (X.act (i p.2⁻¹) p.1))) :
    ∃ T : X.V →L[ℂ] C(K, ℂ), ∀ x k, T x k = L (X.act (i k⁻¹) x) := by
  refine ⟨{
    toFun := fun x ↦ ⟨fun k ↦ L (X.act (i k⁻¹) x),
      h.comp (continuous_const.prodMk continuous_id)⟩,
    map_add' := by
      intro x y
      apply ContinuousMap.ext
      intro k
      change L (X.act (i k⁻¹) (x + y)) =
        L (X.act (i k⁻¹) x) + L (X.act (i k⁻¹) y)
      simp only [map_add],
    map_smul' := by
      intro r x
      apply ContinuousMap.ext
      intro k
      change L (X.act (i k⁻¹) (r • x)) =
        r • L (X.act (i k⁻¹) x)
      simp only [map_smul, RingHom.id_apply],
    cont := ContinuousMap.continuous_of_continuous_uncurry _ h
  }, ?_⟩
  intro x k
  rfl

theorem coefficient_at_one {G K : Type} [Group G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (X : Action G) (i : K →* G) (L : X.V →L[ℂ] ℂ)
    (T : X.V →L[ℂ] C(K, ℂ)) (ht : ∀ x k, T x k = L (X.act (i k⁻¹) x)) (v : X.V) :
    T v 1 = L v := by
  simpa using ht v (1 : K)

theorem coefficient_translate {G K : Type} [Group G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] (X : Action G) (i : K →* G) (L : X.V →L[ℂ] ℂ)
    (T : X.V →L[ℂ] C(K, ℂ)) (ht : ∀ x k, T x k = L (X.act (i k⁻¹) x)) (a k : K) (v : X.V) :
    T (X.act (i a) v) k = T v (a⁻¹ * k) := by
  rw [ht, ht, mul_inv_rev, inv_inv, map_mul i, map_mul X.act]
  all_goals rfl

theorem compact_l2_pair {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (x y : C(K, ℂ)) :
    ⟪ContinuousMap.toLp 2 μ ℂ x, ContinuousMap.toLp 2 μ ℂ y⟫_ℂ = ∫ k, ⟪x k, y k⟫_ℂ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ) x, ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ) y] with k hx hy
  exact congrArg₂ (Inner.inner ℂ) hx hy

theorem compact_l2_detect {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (x : C(K, ℂ))
    (k : K) (h : x k ≠ 0) :
    ContinuousMap.toLp 2 μ ℂ x ≠ 0 := by
  intro hx
  have hx' : ContinuousMap.toLp 2 μ ℂ x = ContinuousMap.toLp 2 μ ℂ (0 : C(K, ℂ)) := by
    rw [map_zero]
    exact hx
  have hx0 : x = 0 :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (E := ℂ) μ hx'
  apply h
  simp [hx0]

theorem compact_translate_pair {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [MeasurableMul K] (μ : Measure K) [μ.IsMulLeftInvariant] (a : K) (x y x' y' : C(K, ℂ))
    (hx : ∀ k, x' k = x (a⁻¹ * k)) (hy : ∀ k, y' k = y (a⁻¹ * k)) :
    (∫ k, ⟪x' k, y' k⟫_ℂ ∂μ) = ∫ k, ⟪x k, y k⟫_ℂ ∂μ := by
  simp_rw [hx, hy]
  exact integral_mul_left_eq_self (μ := μ) (fun k ↦ ⟪x k, y k⟫_ℂ) a⁻¹

end BMSZ.Theory.Paper.JAMS.CompactRow
