import CombUnipotent.Analysis.NativeRallisDilationGlobal

/-! # Fixing the phase of a normalized fourth root on a connected set -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical


theorem on_diagonal {z : ℂ} (h : z.re = |z.im|) : (z ^ 4).re ≤ 0 := by
  have h₀ : (z^2).re = 0 := by
    rw [pow_two,Complex.mul_re,h,← sq,← sq,sq_abs,sub_self]
  rw [show 4 = 2 * 2 from rfl,pow_mul,pow_two,Complex.mul_re,h₀]
  nlinarith [sq_nonneg (z^2).im]

theorem component {K : Type*} [TopologicalSpace K] {V : Set K} (hc : IsPreconnected V)
    {v : K} (hv : v ∈ V) {f : K → ℂ} (hf : Continuous f) (h₀ : f v = 1)
    (h : ∀ z ∈ V, 0 < ((f z)^4).re) (z : K) (hz : z ∈ V) :
    ‖f z‖ ≤ 2 * (f z).re := by
  have ha : |(f z).im| < (f z).re := by
    by_contra! he
    obtain ⟨a,ha,heq⟩ := hc.intermediate_value₂ hz hv hf.re.continuousOn
      hf.im.abs.continuousOn he (by simp [h₀])
    exact not_le.mpr (h a ha) (on_diagonal heq)
  have ht := Complex.norm_le_abs_re_add_abs_im (f z)
  rw [abs_of_pos ((abs_nonneg _).trans_lt ha)] at ht
  linarith

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {S : Subgroup K}

theorem uniform_real (hc : ConnectedAtOne K) {d : K → ℝ} (hd : Continuous d)
    (hp : ∀ x, 0 ≤ d x) (hs : ∀ x, d x = 0 → x ∈ S)
    {Z : ℕ → K → ℂ} (hZ : ∀ n, Continuous (Z n)) (hi : ∀ n, Z n 1 = 1)
    (hf : ∀ n (m : S) x, Z n (m.val*x) = Z n x) {a : ℝ}
    (hu : ∀ᶠ x in 𝓝 (1:K), ∀ n, a ≤ ‖Z n x‖ ∧ 0 < ((Z n x)^4).re) :
    ∃ ε > 0, ∀ x, d x < ε → ∀ n, a/2 ≤ (Z n x).re := by
  obtain ⟨V,hv,hv',hcv⟩ := hc _ hu
  have hb (x) (hx : x ∈ V) (n : ℕ) : a/2 ≤ (Z n x).re := by
    have hh := component hcv (mem_of_mem_nhds hv) (hZ n) (hi n)
      (fun z hz ↦ (hv' hz n).2) x hx
    linarith [(hv' hx n).1]
  apply small_set hd hp
  intro x hx
  have hc₁ : Tendsto (fun y ↦ x⁻¹*y) (𝓝 x) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (inv_mul_cancel x)
  filter_upwards [hc₁ hv] with y hy
  intro n
  have he := hf n ⟨x,hs x hx⟩ (x⁻¹*y)
  change Z n (x * (x⁻¹*y)) = _ at he
  rw [mul_inv_cancel_left] at he
  rw [he]
  exact hb _ hy n

end BMSZ.Analysis.StarExact.Dilation
