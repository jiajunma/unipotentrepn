import CombUnipotent.Analysis.OpenCellCompactOneParamDirection

/-! # One-parameter subgroups lift through finite matrix kernels -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace OneParam
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  {R : Type*} [TopologicalSpace R] [Monoid R] (T : G →* R)
  (hc : IsClosedMap T) (hk : {g | T g = 1}.Finite)

theorem recover {M : Type*} [Monoid M] (f : ℝ → M) (h : ∀ x y, f (x+y) = f x*f y)
    (x : ℝ) (n : ℕ) : f (part x n) ^ (2^n : ℕ) = f x := by
  induction n with
  | zero => simp [part]
  | succ n ih => rw [pow_succ',pow_mul,sq,← h,half,ih]

include hc hk in
theorem lift (f : ℝ → R) (hf : ContinuousAt f 0) (h₀ : f 0 = 1)
    (hm : ∀ x y, f (x+y) = f x*f y) (h : ∀ᶠ t in 𝓝 0, f t ∈ Set.range T) :
    ∃ d, Direction d ∧ T ∘ d = f := by
  have ht : Tendsto f (𝓝 0) (𝓝 1) := h₀ ▸ hf.tendsto
  obtain ⟨v,hv,hv',he⟩ := Cayley.germ hc hk f ht h h₀
  obtain ⟨s,hs,hi⟩ := Cayley.local_inj hk
  have h₁ : Tendsto v (𝓝 0) (𝓝 1) := hv ▸ hv'.tendsto
  have hx : Tendsto Prod.fst (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuous_fst.tendsto _
  have hy : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuous_snd.tendsto _
  have hz := hx.add hy
  rw [add_zero] at hz
  have hxy := (h₁.comp hx).mul (h₁.comp hy)
  rw [one_mul] at hxy
  have hl : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), v (z.1+z.2) = v z.1 * v z.2 := by
    filter_upwards [(h₁.comp hz) hs,hxy hs,hx.eventually he,hy.eventually he,hz.eventually he]
      with z h₁ h₂ hx hy hz
    apply hi h₁ h₂
    exact hz.trans ((hm _ _).trans ((congrArg₂ _ hx.symm hy.symm).trans (map_mul _ _ _).symm))
  obtain ⟨d,hd,h'⟩ := global v hl hv hv'
  refine ⟨d,hd,funext fun t ↦ ?_⟩
  obtain ⟨n,hn,hₙ⟩ := ((shrink t).eventually (he.and h')).exists
  rw [Function.comp_apply,← recover d hd.add t n,map_pow,hₙ,
    show T (v (part t n)) = f (part t n) from hn,recover f hm]
end OneParam
end Compact
end BMSZ.Analysis.OpenCell
