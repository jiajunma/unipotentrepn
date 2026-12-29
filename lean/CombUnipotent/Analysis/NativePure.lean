import CombUnipotent.Analysis.NativeTypes
import CombUnipotent.Analysis.IntegralFockSource
import CombUnipotent.Analysis.IntegralTenTensor

/-! # Reproducing either variable in the Hausdorff full lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Analytic

open MeasureTheory QuotientDual InductionStep Heisenberg Symplectic Module

variable {G H E K W ι : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} (Ω : Heisenberg.Oscillator (G × H) l) (π : H →* (E →L[ℂ] E))

def fixVector (x : E) : Model l →L[ℂ] Lift Ω π :=
  ⟨(Analytic.pure Ω π).flip x, (continuous_pure Ω π).comp (continuous_id.prodMk continuous_const)⟩

def specialize {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z) (hc : Continuous fun z : X × Y ↦ f z.1 z.2) (x : X) :
    Y →L[ℂ] Z :=
  ⟨f x, hc.comp ((continuous_const (y := x)).prodMk continuous_id)⟩

def fixModel (v : Model l) : E →L[ℂ] Lift Ω π :=
  specialize (Analytic.pure Ω π) (continuous_pure Ω π) v

variable [Group K] [TopologicalSpace K] [MeasurableSpace K] {i : K →* H} {dk : Measure K}

theorem rank_of_reproduced (h : Admissible dk i π) {v : Model l}
    (hv : Reproduced dk i (rightAction Ω) v) :
    FiniteDimensional ℂ (LinearMap.range (Analytic.pure Ω π v)) := by
  have := separating_lift Ω π
  obtain ⟨κ, hc, hf, hr⟩ := hv
  obtain ⟨S, hS, hs⟩ := h κ hc hf
  apply Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.range ((Analytic.pure Ω π v).comp S.subtype))
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hs x
  refine ⟨⟨y, hy⟩, ?_⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  change (L.comp (fixModel Ω π v)) y = (L.comp (fixVector Ω π x)) v
  rw [hxy, hr]
  apply integral_congr_ae
  filter_upwards with k
  exact congrArg (fun z ↦ κ k * L z) (source_inv Ω π (i k) v x).symm

variable [AddCommGroup W] [Module ℂ W]
  {φ : Pol ι →ₗ[ℂ] Model l} {d : Coordinate W → Module.End ℂ (Pol ι)}

theorem fix_of_reproduced (h : CompactTypes dk φ ((rightAction Ω).comp i) d) {x : E}
    (hx : Reproduced dk i π x) :
    ∃ U : Submodule ℂ (Pol ι), NoetherianAction d U ∧
      ∀ p, ∃ q ∈ U, Analytic.pure Ω π (φ q) x = Analytic.pure Ω π (φ p) x := by
  have := separating_lift Ω π
  obtain ⟨κ, hc, hf, hr⟩ := hx
  obtain ⟨U, hU, hu⟩ := h κ hc hf
  refine ⟨U, hU, fun p ↦ ?_⟩
  obtain ⟨q, hq, he⟩ := hu p
  refine ⟨q, hq, ?_⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  change (L.comp (fixVector Ω π x)) (φ q) = (L.comp (fixModel Ω π (φ p))) x
  rw [he, hr]
  apply integral_congr_ae
  filter_upwards with k
  change κ k * L (Analytic.pure Ω π (Symplectic.source Ω (i k⁻¹) (φ p)) x) =
    κ k * L (Analytic.pure Ω π (φ p) (π (i k) x))
  rw [source_inv, map_inv i, inv_inv]

end BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
