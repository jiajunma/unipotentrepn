import CombUnipotent.Analysis.StarCompactSplit

/-! # The entire equivariant double lift over the smaller signatures -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {ι E W G D : Type*} [Fintype ι] {F J H : ι → Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] [∀ i, TopologicalSpace (F i)]
  [∀ i, IsTopologicalAddGroup (F i)] [∀ i, PolynormableSpace ℂ (F i)]
  [∀ i, FirstCountableTopology (F i)]
  [∀ i, AddCommGroup (J i)] [∀ i, Module ℂ (J i)] [∀ i, TopologicalSpace (J i)]
  [∀ i, IsTopologicalAddGroup (J i)] [∀ i, PolynormableSpace ℂ (J i)]
  [∀ i, FirstCountableTopology (J i)]
  (π : G → E →L[ℂ] E) (ρ : G → W →L[ℂ] W)
  (τ : D → W →L[ℂ] W) (hτ : ∀ k g w, τ k (ρ g w) = ρ g (τ k w))
  (a : ∀ i, G → F i →L[ℂ] F i) (b : ∀ i, H i → F i →L[ℂ] F i)
  (c : ∀ i, H i → J i →L[ℂ] J i)
  (hc : ∀ i g h x, a i g (b i h x) = b i h (a i g x))
  (v : ∀ i, D → J i →L[ℂ] J i)
  (hv : ∀ i k h z, v i k (c i h z) = c i h (v i k z))

open IntegralTests

theorem full_exchange_sum (e : W ≃L[ℂ] (∀ i, Full (diagonal (b i) (c i))))
    (he : ∀ g w i, e (ρ g w) i = small (a i) (b i) (c i) (hc i) g (e w i))
    (he' : ∀ k w i, e (τ k w) i = second (b i) (c i) (v i k) (hv i k) (e w i)) :
    ∃ u : Full (diagonal π ρ) ≃L[ℂ]
        (∀ i, Full (diagonal (first π (a i) (b i) (hc i)) (c i))),
      ∀ k w, u (second π ρ (τ k) (hτ k) w) = piAct (fun i k ↦
        second (first π (a i) (b i) (hc i)) (c i) (v i k) (hv i k)) k (u w) := by
  obtain ⟨d,hd⟩ := split_equivariant π ρ τ hτ (fun i ↦ small (a i) (b i) (c i) (hc i))
    (fun i k ↦ second (b i) (c i) (v i k) (hv i k))
    (fun i k ↦ small_commutes (a i) (b i) (c i) (hc i) (v i k) (hv i k)) e he he'
  choose L hL using fun i ↦ full_exchange π (a i) (b i) (c i) (hc i)
  refine ⟨d.trans (ContinuousLinearEquiv.piCongrRight L),fun k w ↦ ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply,hd]
  funext i
  exact full_exchange_equivariant π (a i) (b i) (c i) (hc i) (v i k) (hv i k)
    (L i) (hL i) (d w i)
end BMSZ.Analysis.StarExact
