import CombUnipotent.Analysis.SymplecticFullBlock

/-! # The full k−2 source of Theorem 7.12(d) with its actual action -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {I : Type*} [Fintype I] {H : I → Type*} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] {l m n : I → ℕ}
  {G L Y : Type*} [Group G] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace Y]
  {B : ∀ i, Oscillator (H i × G) (l i)} {C : ∀ i, Oscillator (Y × H i) (m i)}
  {O : ∀ i, Oscillator (L × H i) (n i)} {j : G →* L} {ι : Y →* L}

namespace Two
attribute [local instance] model_poly CompletedTensor.polynormable

open StarExact StarExact.IntegralTests Heisenberg.TensorIdentification

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  (π : G →* (E →L[ℂ] E))
  (hs : ∀ i, ∃ X, Splits X (O i) (B i) (C i) j ι)

theorem smaller_full :
    ∃ e : Full (StarExact.diagonal π (fullBlock O ∘ j)) ≃L[ℂ]
        (∀ i, iteratedFull π (B i) (C i)),
      ∀ k z, e (second π (fullBlock O ∘ j) (fullBlock O (ι k)) (block_commutes hs k) z) =
        piAct (fun i ↦ ⇑(full (C i) (full (B i) π))) k (e z) := by
  choose X hX using fun i ↦ hs i
  choose r hr ht using fun i ↦ full_presentation (hX i)
  obtain ⟨e,he⟩ := full_exchange_sum π (fullBlock O ∘ j) (fullBlock O ∘ ι) (block_commutes hs)
    (fun i ↦ source (B i)) (fun i ↦ (target (B i)).act) (fun i ↦ source (C i))
    (fun i ↦ reversed (B i)) (fun i ↦ (target (C i)).act) (fun i ↦ commutes (C i))
    (ContinuousLinearEquiv.piCongrRight r) (fun g w i ↦ hr i g (w i)) (fun k w i ↦ ht i k (w i))
  refine ⟨e,fun k z ↦ ?_⟩
  exact he k z

end Two
end BMSZ.Analysis.Symplectic
