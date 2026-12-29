import CombUnipotent.Howe.SobolevDomination

/-!
# A normalization test for finite compact estimates

If a homogeneous quantity is not bounded by finitely many test
seminorms, there is a net where the quantity is one and every
test seminorm tends to zero. The index includes all finite sets
of tests and does not need an enumeration of the directions.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable [TopologicalSpace E] {ι : Type} (T : ι → E →L[ℂ] E) (p : Seminorm ℂ E)
  (f : E → ℝ) (hf : ∀ (c : ℂ) x, f (c • x) = ‖c‖ * f x)

include hf in
theorem normalize {s : Finset ι} {r : ℝ} (hr : 0 < r) (x : E) (b : ℝ)
    (hb : 0 ≤ b) (ht : ∀ i ∈ s, p (T i x) ≤ b) (h : r*b < f x) :
    ∃ y, f y = 1 ∧ ∀ i ∈ s, p (T i y) ≤ 1/r := by
  have hx := (mul_nonneg hr.le hb).trans_lt h
  let c : ℂ := (f x : ℂ)⁻¹
  have hc : ‖c‖ = (f x)⁻¹ := by simp [c,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  refine ⟨c • x,by rw [hf,hc,inv_mul_cancel₀ hx.ne'],fun i hi ↦ ?_⟩
  rw [map_smul,map_smul_eq_mul,hc,inv_mul_eq_div]
  exact (div_le_div_iff₀ hx hr).mpr (by rw [one_mul,mul_comm];exact
    (mul_le_mul_of_nonneg_left (ht i hi) hr.le).trans h.le)

include hf in
theorem normalized_net (h : ¬ Dominated (fun R ↦ R ∈ Set.range T) p f) :
    ∃ y : (Finset ι × ℕ) → E, (∀ k, f (y k) = 1) ∧
      ∀ i, Tendsto (fun k ↦ p (T i (y k))) atTop (𝓝 0) := by
  have hy (k : Finset ι × ℕ) :
      ∃ y, f y = 1 ∧ ∀ i ∈ k.1, p (T i y) ≤ 1 / ((k.2 : ℝ) + 1) := by
    have hr : 0 < (k.2 : ℝ) + 1 := by positivity
    by_contra hh
    apply h
    refine ⟨k.1.image T,_,hr.le,?_,fun x b hb ht ↦ le_of_not_gt ?_⟩
    · intro R hR
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hR
      exact Set.mem_range_self _
    exact fun hx ↦ hh (normalize T p f hf hr x b hb (fun i hi ↦ ht _ (Finset.mem_image_of_mem T hi)) hx)
  choose y he ht using hy
  refine ⟨y,he,fun i ↦ ?_⟩
  have hh : Tendsto (fun k : Finset ι × ℕ ↦ 1/((k.2 : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (show Tendsto (fun k : Finset ι × ℕ ↦ k.2) atTop atTop from
        tendsto_atTop.2 fun n ↦ (eventually_ge_atTop ((∅ : Finset ι),n)).mono fun _ hk ↦ hk.2)
  refine squeeze_zero' (Eventually.of_forall fun k ↦ apply_nonneg p _) ?_ hh
  filter_upwards [eventually_ge_atTop (({i} : Finset ι),0)] with k hk
  exact ht k i (hk.1 (Finset.mem_singleton_self i))

end BMSZ.Howe.Moderate
