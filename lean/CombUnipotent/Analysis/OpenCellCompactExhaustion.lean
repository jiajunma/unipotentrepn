import CombUnipotent.Analysis.OpenCellCompactCut

/-! # A smooth exhaustion from one defining equation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K G E U F V X Y : Type*}
  [MeasurableSpace G] [TopologicalSpace K] [MeasurableSpace K]
  [CompactSpace K] [OpensMeasurableSpace K]
  {dk : Measure K} {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {a : F →L[ℂ] X} {b : V →L[ℂ] Y}
  {A : G → Pairing E U} {S : G → Pairing X Y}
  {r : Seminorm ℂ (CompletedTensor E X)} {s : Seminorm ℂ (CompletedTensor U Y)}
  {c : ℝ}

def profile (n : ℕ) (t : ℝ) := Real.smoothTransition (n * t^2 - 1)

theorem profile_smooth (n) : ContDiff ℝ ∞ (profile n) := by
  apply Real.smoothTransition.contDiff.comp (f := fun t : ℝ ↦ (n:ℝ) * t^2 - 1)
  fun_prop

theorem profile_eventually (n) : profile n =ᶠ[𝓝 0] 0 := by
  have h : Continuous (fun t : ℝ ↦ (n:ℝ) * t^2 - 1) := by fun_prop
  filter_upwards [(h.tendsto 0).eventually (gt_mem_nhds
    (by simp : (n:ℝ)* (0:ℝ)^2 - 1 < 0))] with t ht
  exact Real.smoothTransition.zero_of_nonpos ht.le

theorem profile_reaches {t : ℝ} (h : t ≠ 0) : ∃ n, profile n t = 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / t^2)
  have h₀ := (div_lt_iff₀ (sq_pos_of_ne_zero h)).mp hn
  exact ⟨n,Real.smoothTransition.one_of_one_le (by linarith)⟩

variable {δ : K → ℝ}

def exhaust (hd : Continuous δ) : Exhaustion {k | δ k ≠ 0} where
  η n k := profile n (δ k)
  supported n k hk := by
    intro hz
    apply (notMem_tsupport_iff_eventuallyEq.mpr _) hk
    exact (hd.tendsto' k 0 hz).eventually (profile_eventually n)
  nonneg _ _ := Real.smoothTransition.nonneg _
  step n k := by
    apply Real.smoothTransition.monotone
    gcongr
    exact Nat.le_succ _
  le_one _ _ := Real.smoothTransition.le_one _
  reaches _ hk := profile_reaches hk

omit [OpensMeasurableSpace K] in
theorem testsOn_of_equation {l : X →L[ℂ] C(K,ℂ)}
    (hd : Continuous δ) (hn : ∀ᵐ k ∂dk, δ k ≠ 0)
    (hl : ∀ x, ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → b =ᶠ[𝓝 0] 0 →
      ∃ y, ∀ k, l (a y) k = (b (δ k) : ℂ) * l x k) : TestsOn dk a l := by
  intro x
  choose f hf using fun n ↦ hl x (profile n) (profile_smooth n) (profile_eventually n)
  let e := exhaust hd
  refine ⟨f,fun n ↦ ?_,?_⟩
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro k
    rw [hf,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ profile n (δ k) from e.nonneg n k)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (e.le_one n k)).trans
      ((l x).norm_coe_le_norm k)
  · filter_upwards [hn] with k hk
    apply tendsto_const_nhds.congr'
    filter_upwards [e.eventually_one hk] with n he
    change profile n (δ k) = 1 at he
    rw [hf,he]
    simp

end Compact
end BMSZ.Analysis.OpenCell
