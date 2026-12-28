import CombUnipotent.Theory.GoodIntegralOscillatorGraph

/-! # Representability of all compact finite averages in the transpose relation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Filter Topology

namespace Relation

variable {G X Y W : Type*} [Group G]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {π : G →* (X →L[ℂ] X)} {σ : G → Y →L[ℂ] Y} {ρ : G → W →L[ℂ] W}
  {C : Pairing W Y} {B : Pairing W X}
  (c : Paired ρ σ C)
  (hc : Continuous fun z : W × X ↦ B z.1 z.2)
  (ha : ∀ g w x, B w (π g x) = B (ρ g⁻¹ w) x)

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {dk : Measure K} {i : K →* G}

def tests (K : Type*) [Group K] [TopologicalSpace K] :=
  {κ : K → ℂ | Continuous κ ∧ FiniteKernel κ}

variable (hs : Smoothing dk (tests K) (fun k w ↦ ρ (i k) w) C.flip)
  (hx : Accepts dk i π {κ | Continuous κ})

omit [TopologicalSpace Y] in
include hc ha hs hx in
theorem compact (x : X) {κ : K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) :
    ∃ v ∈ domain B C, ∀ L : X →L[ℂ] ℂ, L v = ∫ k, κ k * L (π (i k) x) ∂dk := by
  obtain ⟨v,hv⟩ := hx κ hk x
  refine ⟨v,mem.mpr ?_,hv⟩
  let A : W →L[ℂ] ℂ := ⟨B.flip x,hc.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨y,hy⟩ := hs κ ⟨hk,hf⟩ A
  refine ⟨y,fun w ↦ ?_⟩
  let L : X →L[ℂ] ℂ := ⟨B w,hc.comp (continuous_const.prodMk continuous_id)⟩
  change C.flip y w = L v
  rw [hv,hy]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  change κ k * B (ρ (i k⁻¹) w) x = κ k * B w (π (i k) x)
  rw [map_inv,ha]

variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
  [CompactSpace K] [BorelSpace K] [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

include c hc ha hs hx in
theorem all (hp : LeftClosed (fun g ↦ π g) σ)
    (ht : ∀ x, Continuous fun k ↦ π (i k) x)
    (hsep : (Kernels.algebra (K := K)).SeparatesPoints) (x : X) :
    ∃ y, ∀ w, C w y = B w x := by
  let N := domain B C
  have hn : IsClosed (N : Set X) := domain_closed c hc ha hp
  have := Moment.separating (X := X)
  have := Moment.separating_quotient hn
  apply mem.mp
  apply (Submodule.Quotient.mk_eq_zero N).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  let M := L.comp N.mkQL
  have hm (κ : K → ℂ) (hk : Continuous κ) (hf : FiniteKernel κ) :
      (∫ k, κ k * M (π (i k) x) ∂dk) = 0 := by
    obtain ⟨v,hv,he⟩ := compact hc ha hs hx x hk hf
    have ht : N.mkQL v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
    exact (he M).symm.trans ((congrArg L ht).trans (map_zero _))
  have hh := Kernels.detect hsep (M.continuous.comp (ht x)) hm 1
  simp only [Function.comp_apply,map_one] at hh
  exact hh

end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
