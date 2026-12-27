import CombUnipotent.Analysis.OpenCellCompactOrbits

/-! # Uniformly controlled products in one-parameter coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Closure
variable {K E : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  {σ : K →* (E →L[ℂ] E)}
  {P : Set (ℝ → K)}

/-- Ordered products in one-parameter coordinates. Only the derivatives in
the real variable at zero are required to vary continuously with `k`. -/
inductive Built (P : Set (ℝ → K)) : (K → ℝ → K) → Prop
  | one : Built P (fun _ _ ↦ 1)
  | axis {p : ℝ → K} (hp : p ∈ P) (hd : Direction p) {a : K → ℝ → ℝ}
      (ha : ∀ k, ContDiff ℝ 2 (a k)) (hz : ∀ k, a k 0 = 0)
      (hc : Continuous fun k ↦ deriv (a k) 0) : Built P (fun k t ↦ p (a k t))
  | mul {p q : K → ℝ → K} (hp : Built P p) (hq : Built P q) :
      Built P (fun k t ↦ p k t * q k t)

variable {p q : K → ℝ → K}

omit [CompactSpace K] [IsTopologicalGroup K] in
theorem Built.zero (h : Built P p) (k : K) : p k 0 = 1 := by
  induction h with
  | one => rfl
  | axis _ hd _ hz _ => simp only [hz,hd.zero]
  | mul _ _ hf hg => simp only [hf,hg,one_mul]

omit [CompactSpace K] in
theorem Built.cont (h : Built P p) (k : K) : Continuous (p k) := by
  induction h with
  | one => exact continuous_const
  | axis _ hd ha _ _ => exact hd.cont.comp (ha k).continuous
  | mul _ _ hf hg => exact hf.mul hg

omit [T2Space E] in
theorem mul_limit (h : ∀ x, Continuous fun k ↦ σ k x)
    (hp : Built P p) (hq : Built P q) {x a b : E} {k : K}
    (ha : Tendsto (delta (fun t ↦ σ (p k t) x)) atTop (𝓝 a))
    (hb : Tendsto (delta (fun t ↦ σ (q k t) x)) atTop (𝓝 b)) :
    Tendsto (delta (fun t ↦ σ (p k t * q k t) x)) atTop (𝓝 (a + b)) := by
  have ht : Tendsto (fun n ↦ p k (step n)) atTop (𝓝 1) := by
    rw [← hp.zero k]
    exact ((hp.cont k).tendsto _).comp step_lim
  have hd := ((jointly h).tendsto _).comp (hb.prodMk_nhds ht)
  rw [map_one] at hd
  refine (ha.add hd).congr (fun n ↦ ?_)
  have he : σ 1 x = x := by rw [map_one]; rfl
  have he' (k l : K) : σ (k*l) x = σ k (σ l x) := by rw [map_mul]; rfl
  simp only [Function.comp_def,delta,hp.zero,hq.zero,one_mul,he,he',map_smul,map_sub]
  rw [← smul_add,add_comm,sub_add_sub_cancel]
end Compact
end BMSZ.Analysis.OpenCell
