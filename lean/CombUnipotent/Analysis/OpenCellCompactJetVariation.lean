import CombUnipotent.Analysis.OpenCellCompactJetTame

/-! # Strong differentiation of products away from the compact subgroup -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
namespace Derivative
variable {K E H : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  [Group H] [TopologicalSpace H] [TopologicalSpace K] [CompactSpace K]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {τ : H →* (E →L[ℂ] E)} {i : K →* H} {L : Set (ℝ → H)} {A B : E →L[ℂ] E}
  {Y : Set (E →L[ℂ] E)}

omit [T2Space E] in
theorem varying {f : ℕ → E →L[ℂ] E}
    (h : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 x))
    {x : E} {v : ℕ → E} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n ↦ f n (v n)) atTop (𝓝 x) := by
  have hb := frechet_baire E
  have he : Equicontinuous (fun n y ↦ f n y) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := f)
      (fun y ↦ (h y).isVonNBounded_range ℂ)).equicontinuous
  refine (h x).congr_uniformity ?_
  rw [tendsto_def]
  intro U hU
  filter_upwards [hv.eventually (he x U hU)] with n hn
  exact hn n

def Diff (σ : K →* (E →L[ℂ] E)) (p : ℝ → K) (A : E →L[ℂ] E) : Prop :=
  ∀ x, Tendsto (delta (fun t ↦ σ (p t) x)) atTop (𝓝 (A x))

omit [CompactSpace K] [TopologicalSpace K] [FirstCountableTopology E] [CompleteSpace E]
  [T2Space E] in
theorem Diff.tends {p : ℝ → K} (h : Diff σ p A) (hp : p 0 = 1) (x) :
    Tendsto (fun n ↦ σ (p (step n)) x) atTop (𝓝 x) := by
  have a := (Complex.continuous_ofReal.continuousAt.tendsto.comp step_lim).smul (h x)
  have ht : Tendsto (fun n ↦ (step n : ℂ) • delta (fun t ↦ σ (p t) x) n + x)
      atTop (𝓝 x) := by simpa [Function.comp_def] using a.add_const x
  refine ht.congr (fun n ↦ ?_)
  have hn : (step n : ℂ) ≠ 0 := by exact_mod_cast (step_pos n).ne'
  rw [delta,smul_inv_smul₀ hn,hp,map_one]
  exact sub_add_cancel _ _

omit [TopologicalSpace H] [T2Space E] in
theorem Diff.mul {p q : ℝ → H}
    (h : Diff τ p A) (h' : Diff τ q B) (hp : p 0 = 1) (hq : q 0 = 1) :
    Diff τ (fun t ↦ p t * q t) (A+B) := by
  intro x
  have hh := varying (f := fun n ↦ τ (p (step n))) (h.tends hp) (h' x)
  refine ((h x).add hh).congr (fun n ↦ ?_)
  have he : τ 1 x = x := by rw [map_one]; rfl
  have he' (k l : H) : τ (k*l) x = τ k (τ l x) := by rw [map_mul]; rfl
  simp only [delta,hp,hq,one_mul,he,he',map_smul,map_sub]
  rw [← smul_add,add_comm,sub_add_sub_cancel]

end Derivative

end Compact
end BMSZ.Analysis.OpenCell
