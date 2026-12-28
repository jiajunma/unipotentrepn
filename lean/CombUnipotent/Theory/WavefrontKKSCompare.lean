import CombUnipotent.Theory.WavefrontKKSWeight

/-! # The same Liouville integral on both sides of a transition -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem kks_compare (C : ClassicalSpace V) (b : Basis ι ℝ E) (d : Basis κ ℝ F)
    {φ : E → Chart V} {ψ : F → Chart V} {r : E → F}
    {w : E → ℝ} {v : F → ℝ} {S : Set E}
    (hs : MeasurableSet S) (hi : Set.InjOn r S)
    (hr : ∀ x ∈ S, DifferentiableAt ℝ r x)
    (he : ∀ x ∈ S, φ =ᶠ[𝓝 x] ψ ∘ r)
    (hφ : ∀ x ∈ S, ParamDensity C b φ x (w x))
    (hψ : ∀ x ∈ S, ParamDensity C d ψ (r x) (v (r x))) (q : Chart V → ℝ≥0∞) :
    (∫⁻ y in r '' S, q (ψ y) * ENNReal.ofReal (v y) ∂d.addHaar) =
      ∫⁻ x in S, q (φ x) * ENNReal.ofReal (w x) ∂b.addHaar := by
  by_cases h : S.Nonempty
  · obtain ⟨a,ha⟩ := h
    have hh : Fintype.card ι = Fintype.card κ := by
      rw [← (hφ a ha).2.1,← (hψ a ha).2.1,(he a ha).eq_of_nhds]
      rfl
    let e := Fintype.equivOfCardEq hh
    obtain ⟨L,hl,hm⟩ := kksBasis_equiv b d e
    rw [kksBasis_integral hm hs hi hr]
    apply setLIntegral_congr_fun hs
    intro x hx
    dsimp only
    rw [(hφ x hx).ratio (hψ x hx) hl (he x hx) (hr x hx),(he x hx).eq_of_nhds,
      Function.comp_apply,ENNReal.ofReal_mul (hψ x hx).nonneg]
    ac_rfl
  rw [Set.not_nonempty_iff_eq_empty.mp h,Set.image_empty]
  simp

end BMSZ.Theory.WavefrontRow.Incidence.Germs
