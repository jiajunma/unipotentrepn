import CombUnipotent.Analysis.OpenCellCompactLevi

/-! # Dense evaluation at one flag from scalar test sections -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction
open scoped InnerProductSpace

variable {G H Y E F W K Q L : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E}
  {M : Induction.Model H Y F W χ ρ}
  [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {P : Picture M K}
variable [Group K] [Group L] [TopologicalSpace L]
  {i : K →* H} {i₁ : L →* G} {ι : L →* K}
  {P₁ : Set (ℝ → L)} {P₂ : Set (ℝ → K)} {Z : Set (ℝ → H)}
open Closure
variable [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
  [IsUniformAddGroup E]
open Frechet

/-- Test sections concentrated on any given neighbourhood along one free orbit. -/
def Peak (M : Induction.Model H Y F W χ ρ) (y : Y) : Prop :=
  ∀ S ∈ 𝓝 (1 : G), ∃ (f : F) (w : G → ℝ), Continuous w ∧ HasCompactSupport w ∧
    0 ≤ w ∧ w 1 ≠ 0 ∧ Function.support w ⊆ S ∧ ∀ g, M.value f (M.a g y) = w g

omit [IsUniformAddGroup E] in
theorem integral_small {w : G → ℝ} {T : G → E} {z x : E} {p : Seminorm ℂ E}
    (hw : Continuous w) (hc : HasCompactSupport w)
    (hn : 0 ≤ w) (h₁ : w 1 ≠ 0) (hp : Continuous p)
    (hs : ∀ g ∈ Function.support w, p (T g - x) < 1/2)
    (hr : Represents μ (fun g ↦ (w g : ℂ) • T g) z) :
    p (((∫ g, w g ∂μ : ℝ) : ℂ)⁻¹ • z - x) < 1 := by
  have hi := hw.integrable_of_hasCompactSupport (μ := μ) hc
  have hj := integral_pos_of_integrable_nonneg_ne_zero hw hi hn h₁
  let t := ∫ g, w g ∂μ
  have h : p (z - (t : ℂ) • x) ≤ t * (1/2) := by
    obtain ⟨L,hL,e⟩ := norming hp (z - (t : ℂ) • x)
    rw [← e,map_sub,(hr L).2,map_smul,smul_eq_mul]
    unfold t
    rw [← integral_complex_ofReal,← integral_mul_const,← integral_sub (hr L).1
      (show Integrable (fun g ↦ (w g : ℂ) * L x) μ from hi.ofReal.mul_const _),← integral_mul_const]
    apply norm_integral_le_of_norm_le (hi.mul_const _)
    filter_upwards with g
    rw [map_smul,smul_eq_mul,← mul_sub,← map_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hn g)]
    by_cases h : w g = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left ((hL _).trans (hs g h).le) (hn g)
  have h₀ : (t : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [← inv_smul_smul₀ h₀ x,← smul_sub,map_smul_eq_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hj.le,inv_mul_lt_iff₀ hj]
  exact h.trans_lt (mul_lt_mul_of_pos_left (by norm_num) hj)

variable [MeasurableMul G] [μ.IsMulLeftInvariant] [SigmaFinite μ]
  [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W]

omit [CompactSpace K] [TopologicalSpace L] in
theorem peak_dense (d : Extension μ M) (h : Peak M (P.base 1))
    (hr : ∀ x, Tendsto (fun g ↦ χ g • ρ g x) (𝓝 1) (𝓝 x)) :
    DenseRange (P.ev 1) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro S hS
  have hN : (fun z ↦ z + x) ⁻¹' S ∈ 𝓝 (0 : E) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hS)
  obtain ⟨p,hp,he⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hN
  have hs : {g | p (χ g • ρ g x - x) < 1/2} ∈ 𝓝 (1 : G) :=
    ((hp.tendsto _).comp ((hr x).sub tendsto_const_nhds)).eventually
      (gt_mem_nhds (by simp : p (x-x) < 1/2))
  obtain ⟨f,w,hw,hc,hn,h₁,hu,hf⟩ := h _ hs
  let a : ℂ := ↑(∫ g, w g ∂μ)
  let z := d.map (pureTensor x f)
  have ht : Represents μ (fun g ↦ (w g : ℂ) • χ g • ρ g x) (P.ev 1 z) := by
    have e (g) : (w g : ℂ) • χ g • ρ g x = (χ g * M.value f (M.a g (P.base 1))) • ρ g x := by
      rw [hf,smul_smul,mul_comm]
    simp_rw [e]
    exact d.formula x f _
  refine ⟨P.ev 1 (a⁻¹ • z),?_,Set.mem_range_self _⟩
  have h' : a⁻¹ • P.ev 1 z - x ∈ p.ball 0 1 :=
    p.mem_ball_zero.mpr (integral_small hw hc hn h₁ hp (fun _ hg ↦ hu hg) ht)
  rw [map_smul]
  simpa only [Set.mem_preimage,sub_add_cancel] using he h'
end Compact
end BMSZ.Analysis.OpenCell
