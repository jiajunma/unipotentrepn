import CombUnipotent.Symmetric.MarkedFieldProducts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Segment averages and centered test products -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Symmetric.Marked.Cartan
open scoped LieGroup Manifold ContDiff
open MeasureTheory Set Filter Topology

theorem segment_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (y v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ f (y + r • v)) (fderiv ℝ f (y + t • v) v) t := by
  have hseg : HasDerivAt (fun r : ℝ => y + r • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add y
  simpa [Function.comp_def] using
    ((hf.differentiable (by simp) (y + t • v)).hasFDerivAt).comp_hasDerivAt t hseg

theorem segment_slope_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (y v : E) :
    ContDiff ℝ ∞ (fun p : E × ℝ ↦ fderiv ℝ f (y + p.2 • (p.1 - y)) v) := by
  have h : ContDiff ℝ ∞ (fun p : E × ℝ ↦ y + p.2 • (p.1 - y)) := by
    fun_prop
  exact ((hf.fderiv_right (m := ∞) (by simp)).comp h).clm_apply contDiff_const

theorem smooth_segment_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, g (x,t)) := by
  exact hg.parametric_intervalIntegral (μ := volume) (n := (⊤ : ℕ∞)) (a := (0 : ℝ)) (b := (1 : ℝ))

theorem segment_factor_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (y v : E) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ f (y + t • (y - y)) v) = fderiv ℝ f y v := by simp [intervalIntegral.integral_const]

theorem segment_slope_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (x y : E) (q : ℝ → ℝ) (hq : Continuous q)
    (hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ f (y + r • (x - y))) (q t) t) :
    (∫ t in (0 : ℝ)..1, q t) = f x - f y := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hq.intervalIntegrable 0 1)
  have hxy : y + (x - y) = x := by abel
  simpa [hxy] using h

theorem segment_expand_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
    [Fintype ι] (B : Basis ι ℝ E) (L : E →L[ℝ] ℝ) (x y : E) :
    L (x - y) = ∑ i, (B.coord i x - B.coord i y) * L (B i) := by
  calc
    L (x - y) = L (∑ i, B.repr (x - y) i • B i) :=
      congrArg L (B.sum_repr (x - y)).symm
    _ = ∑ i, B.repr (x - y) i • L (B i) := by
      simp only [map_sum, map_smul]
    _ = ∑ i, (B.coord i x - B.coord i y) * L (B i) := by
      apply Finset.sum_congr rfl
      intro i _
      have h : B.repr (x - y) i = B.coord i x - B.coord i y := by
        change B.repr (x - y) i = B.repr x i - B.repr y i
        rw [map_sub, Finsupp.sub_apply]
      rw [h, smul_eq_mul]

theorem segment_integral_expand {ι : Type} [Fintype ι] (g : ι → ℝ → ℝ) (a : ι → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    (∫ t in (0 : ℝ)..1, ∑ i, a i * g i t) = ∑ i, a i * (∫ t in (0 : ℝ)..1, g i t) := by
  calc
    (∫ t in (0 : ℝ)..1, ∑ i, a i * g i t) =
        ∑ i, ∫ t in (0 : ℝ)..1, a i * g i t := by
      exact intervalIntegral.integral_finsetSum (s := Finset.univ)
        (f := fun i t ↦ a i * g i t)
        (fun i _ ↦ (continuous_const.mul (hg i)).intervalIntegrable _ _)
    _ = ∑ i, a i * (∫ t in (0 : ℝ)..1, g i t) := by
      simp_rw [intervalIntegral.integral_const_mul]

theorem sum_real_test_apply {A : SmoothGroup} {ι : Type} (s : Finset ι) (u : ι → A.Test)
    (g : A.G) :
    (∑ i ∈ s, u i) g = ∑ i ∈ s, u i g := by
  let ev : A.Test →+ ℝ :=
    { toFun := fun f ↦ f g
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact map_sum ev u s

theorem test_centered_product {A : SmoothGroup} (X : A.lie) (u v : A.Test) :
    X ((u - (u 1) • (1 : A.Test)) * v) 1 = X u 1 * v 1 := by
  have hval : (u - (u 1) • (1 : A.Test)) 1 = 0 := by
    change u 1 - u 1 * 1 = 0
    simp
  have hder : X (u - (u 1) • (1 : A.Test)) 1 = X u 1 := by
    calc
      X (u - (u 1) • (1 : A.Test)) 1 =
          (X u - X ((u 1) • (1 : A.Test))) 1 := by rw [map_sub]
      _ = (X u - 0) 1 := by rw [derivation_real_constant X (u 1)]
      _ = X u 1 := by
        change X u 1 - 0 = X u 1
        simp
  rw [test_product_apply X (u - (u 1) • (1 : A.Test)) v 1, hval, hder]
  simp only [zero_mul, zero_add]
  exact mul_comm _ _

theorem smooth_real_pullback {A : SmoothGroup} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c : A.G → E} (hc : ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,E) ∞ c) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℝ) ∞ (fun a ↦ f (c a)) := by exact (contMDiff_iff_contDiff.mpr hf).comp hc

theorem smooth_real_coordinate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
    [Fintype ι] (B : Basis ι ℝ E) [FiniteDimensional ℝ E] (i : ι) :
    ContDiff ℝ ∞ (B.coord i) := by exact (B.coord i).toContinuousLinearMap.contDiff

end BMSZ.Counting.Symmetric.Marked.Cartan
