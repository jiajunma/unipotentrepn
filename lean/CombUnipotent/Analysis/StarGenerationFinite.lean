import CombUnipotent.Analysis.StarGenerationSeparate

/-! # Scalar lower bounds restricted to the compact finite dual -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay.Weight
open MeasureTheory Filter Topology QuotientDual OpenCell.Frechet

variable {K : Type*} [Group K]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [MeasurableMul G] {dg : Measure G} [dg.IsMulLeftInvariant]
  {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {i : K →* G} {t : G →* X →L[ℂ] X}
  {w : G → ℝ} (W : Weight dg w)

/-- The coefficient norm is tested only on the compact finite dual. -/
def FiniteLower (i : K →* G) (t : G →* X →L[ℂ] X) (v : X) : Prop :=
  ∀ n, ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ L : X →L[ℂ] ℂ, CompactFunctional i t L →
    Integrable (fun g ↦ W.size n g * ‖L (t g v)‖) dg →
      ∀ x, ‖L x‖ ≤ p x * ∫ g, W.size n g * ‖L (t g v)‖ ∂dg

variable (hw : ∀ k g, w (i k * g) = w g)

include hw in
theorem stable (n : ℕ) (v : X) (k : K) {x : X}
    (h : x ∈ W.ball (fun g ↦ t g v) n) :
    t (i k) x ∈ W.ball (fun g ↦ t g v) n := by
  obtain ⟨f,hf,hb,he⟩ := h
  have h₀ (g : G) := hw k⁻¹ g
  simp only [map_inv] at h₀
  let q (g : G) := (i k)⁻¹ * g
  have hm := measurePreserving_mul_left dg (i k)⁻¹
  refine ⟨f ∘ q,⟨hf.1.comp (continuous_const.mul continuous_id),fun m ↦ ?_⟩,?_,fun L ↦ ?_⟩
  · simpa only [Function.comp_def,h₀,q] using hm.integrable_comp_of_integrable (hf.2 m)
  · intro g
    simpa only [size,h₀,q,Function.comp_apply] using hb ((i k)⁻¹*g)
  have hL := he (L.comp (t (i k)))
  have hq (g : G) : t (i k) (t (q g) v) = t g v := by
    change (t (i k) * t ((i k)⁻¹*g)) v = _
    rw [← map_mul,mul_inv_cancel_left]
  constructor
  · have hu := hm.integrable_comp_of_integrable hL.1
    change Integrable (fun g ↦ f (q g) * L (t (i k) (t (q g) v))) dg at hu
    simpa only [hq,Function.comp_apply] using hu
  · change (L.comp (t (i k))) x = _
    rw [hL.2]
    have ht := integral_mul_left_eq_self (μ := dg)
      (fun g ↦ f g * L (t (i k) (t g v))) (i k)⁻¹
    change (∫ g, f (q g) * L (t (i k) (t (q g) v)) ∂dg) = _ at ht
    simpa only [hq,Function.comp_apply,ContinuousLinearMap.comp_apply] using ht.symm

variable [OpensMeasurableSpace G] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  [ContinuousSMul ℂ X] [BaireSpace X] [FirstCountableTopology X]
  [Module ℝ X] [IsScalarTower ℝ ℂ X] [LocallyConvexSpace ℝ X]

include dk hw in
theorem finite_controlled (hi : Continuous i) (hc : ∀ x, Continuous fun g ↦ t g x)
    {v : X} (h : W.FiniteLower i t v)
    (hr : ∀ f ∈ Rapid dg w, ∃ x, Decay.Represents dg (fun g ↦ t g v) f x) (n : ℕ) :
    ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ x, p x ≤ 1 →
      x ∈ closure (W.ball (fun g ↦ t g v) n) := by
  obtain ⟨p,hp,hp'⟩ := h n
  refine ⟨p,hp,fun x hx ↦ ?_⟩
  by_contra hn
  obtain ⟨L,t',hl,ht⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (W.convex_ball _ n).closure isClosed_closure hn
  have ht' : 0 ≤ t' := le_of_lt (by simpa using hl 0 (subset_closure (W.zero_ball _ n)))
  obtain ⟨T,s,hT,hs,hx',hb⟩ := finite_separation (dk := dk) (i := i) (t := t)
    (fun y ↦ (hc y).comp hi) (B := W.ball (fun g ↦ t g v) n)
    (fun k y ↦ W.stable hw n v k) ht' (x := x) (L := L) ht
    (fun y hy ↦ (hl _ (subset_closure hy)).le)
  obtain ⟨hi',hb'⟩ := W.polar n (T.continuous.comp (hc v)) hs (by
    intro f hf hf'
    obtain ⟨z,hz⟩ := hr f hf
    exact ⟨(hz T).1,by
      simp only [Function.comp_apply,← (hz T).2]
      exact hb z ⟨f,hf,hf',hz⟩⟩)
  exact hx'.not_ge ((Complex.re_le_norm _).trans ((hp' T hT hi' x).trans
    ((mul_le_mul_of_nonneg_left hb' (apply_nonneg p x)).trans
      (mul_le_of_le_one_left hs hx))))

end BMSZ.Analysis.StarExact.Decay.Weight
