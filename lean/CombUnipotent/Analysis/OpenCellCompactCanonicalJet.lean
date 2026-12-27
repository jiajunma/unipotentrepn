import CombUnipotent.Analysis.OpenCellCompactCanonicalValue

/-! # Weak smoothness yields actual scalar section jets -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace Values
variable {J K H : Type*} [Group J] [Group K] [Group H]
  [TopologicalSpace J] [IsTopologicalGroup J] [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace H] [IsTopologicalGroup H]
  {P : Subgroup J} {i : K →* J} {b : H →* J}
  {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  {l : F →L[ℂ] C(K,ℂ)} {v : F → H → ℂ} {c : P →* ℂ}
  (L : Values P i b l v) (hP : IsClosed (P : Set J)) (hi : Continuous i)
  (h : ∀ x : J, ∃ t : P, ∃ k, x = t * i k)
  (hc : Continuous c) (he : ∀ t : P, L.scalar t = c t)
open Closure
variable [PolynormableSpace ℂ F] [CompleteSpace F]
  {π : J →* (F →L[ℂ] F)} {V : Set (ℝ → H)}
  (hb : Continuous b) (hπ : ∀ g x y, L.value (π g x) y = L.value x (y*g))
  (hw : ∀ d ∈ V, Smooth ((π ∘ b) ∘ d))

include L hP hi h hc he hb hπ hw in
omit [IsTopologicalGroup H] in
theorem order (x : F) (n : ℕ) : Extension.order V (v x) n := by
  have hc' (y : F) : Continuous (v y) := by
    rw [show v y = L.value y ∘ b from funext (fun k ↦ (L.target y k).symm)]
    exact (L.continuous hP hi h hc he y).comp hb
  induction n generalizing x with
  | zero => exact hc' x
  | succ n ih =>
    refine ⟨hc' x,fun d hd ↦ ?_⟩
    let T (t : ℝ) := π (b (d t)) x
    have hs (f : F →L[ℂ] ℂ) : ContDiff ℝ 2 (f ∘ T) := (hw d hd x f).of_le (by simp)
    obtain ⟨w,hw⟩ := delta_limit hs
    refine ⟨v w,ih w,fun y ↦ ?_⟩
    obtain ⟨ev,hev⟩ := L.at_point h y
    have hy : (fun t ↦ v x (y*d t)) = ev ∘ T := by
      funext t
      dsimp only [Function.comp_apply,T]
      rw [hev,← L.target _ y,hπ,← map_mul,L.target]
    rw [hy,← hev,hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨step_lim,Eventually.of_forall fun n ↦ (step_pos n).ne'⟩
    have hg := ((hs ev).differentiable (by simp) 0).hasDerivAt
    have hsel : deriv (ev ∘ T) 0 = ev w := by
      apply tendsto_nhds_unique (hg.tendsto_slope_zero.comp ht)
      simpa only [Function.comp_def,delta,map_smul,map_sub,smul_eq_mul,Complex.real_smul,
        Complex.ofReal_inv,zero_add] using (ev.continuous.tendsto _).comp hw
    rw [← hsel]
    exact hg.tendsto_slope_zero

include L hP hi h hc he hb hπ hw in
theorem coordinate {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {R : H →* (D →L[ℝ] D)} {u : N → H} (hu : Extension.Product V u)
    (S : Extension.MatrixFrame R u) (hR : Continuous R)
    (ht : ∀ d ∈ V, ContDiff ℝ ∞ (R ∘ d))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : X → H}
    (hcg : Continuous g) (hg : ContDiff ℝ ∞ (Induction.Packing.graph R ∘ g)) (x : F) :
    ContDiff ℝ ∞ (fun z ↦ v x (g z)) := by
  have h₁ := hu.matrix (A := D →L[ℝ] D) (R := R) ht
  obtain ⟨u',h0,hd,hu'⟩ := S.retract (A := D →L[ℝ] D) (R := R)
    hR hu.continuous hu.zero h₁.1
  rw [contDiff_infty]
  exact fun n ↦ hu.regularity (A := D →L[ℝ] D) (R := R) h0 hd hu' hcg hg.fst hg.snd
    (L.order hP hi h hc he hb hπ hw x n)

end Values
end Compact
end BMSZ.Analysis.OpenCell
