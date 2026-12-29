import CombUnipotent.LeviExtension.CompactModelRange
import CombUnipotent.LeviExtension.CompactModelChartRestriction
import CombUnipotent.LeviExtension.CompactModelChartOverlap

/-! # Compact evaluation on the original fixed-vector space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Induction
open Analysis.StarExact.Decay
open scoped Classical

variable {G H E F W : Type} [Group G] [Group H]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    {π : G →* (E →L[ℂ] E)} {M : Model H H F W 1 π}
    [TopologicalSpace H] {K : Subgroup H}
    (P : Picture M K)

variable {S : Type} [Group S] {ι : G →* H} {η : S →* H} {θ : S → ℂ}
    [IsTopologicalGroup H]

omit [IsTopologicalGroup H] in
/-- Translating at one records the two covariance laws. -/
theorem chart_covariant_at_one
    (hl : ∀ g y, M.a g y = ι g⁻¹ * y)
    (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, P.base k = (k : H))
    (hs : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val)
    (g : G) (s : S) (k : K) (h : ι g * η s = K.subtype k) (w : fixed M.δ) :
    P.ev 1 (M.target k w) = θ s • π g (P.ev 1 w) := by
  rw [chart_translate P hr hb,one_mul]
  have hu := chart_overlap P hb ι η θ (chart_covariance ι hl)
    (chart_scalar η θ hs) w g s k h 1
  rwa [mul_one] at hu

theorem chartModule_iff [SeparatingDual ℂ E]
    (hl : ∀ g y, M.a g y = ι g⁻¹ * y)
    (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, P.base k = (k : H))
    (hs : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val)
    (a : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (T : K →* Module.End ℂ V), continuousTest T →
        typeImage (M.target.comp K.subtype) T (P.ev 1) = chartWeights K.subtype ι η θ π T)
    (f : K → E) :
    f ∈ chartModule K.subtype ι η θ π ↔
      ∃ w : finiteSpace K.subtype M.target, chartRestriction P w.val = f := by
  constructor
  · intro hf
    obtain ⟨w,hw⟩ := realize_chartModule a hf
    have e : chartRestriction P w = f := by
      funext k
      change P.ev k w = f k
      have h : P.ev 1 (M.target k w) = f k := hw k
      rwa [chart_translate P hr hb,one_mul] at h
    exact ⟨⟨w,(chartRestriction_iff P hr hb w).mp (by rw [e]; exact hf.1)⟩,e⟩
  · rintro ⟨w,rfl⟩
    refine ⟨(chartRestriction_iff P hr hb w).mpr w.prop,?_⟩
    exact chart_overlap P hb ι η θ (chart_covariance ι hl) (chart_scalar η θ hs) w.val

end BMSZ.Theory.LeviExtension
