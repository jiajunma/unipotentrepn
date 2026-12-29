import CombUnipotent.Howe.ModeratePowers

/-!
# From vanishing on normalized nets to seminorm comparison

Normalize the sum over a finite family so each individual term is
bounded. Vanishing of every term then contradicts this normalization.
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
variable [TopologicalSpace E] {ι β : Type} [Fintype β] (p : Seminorm ℂ E)
  (R : ι → E →L[ℂ] E) (F : β → Module.End ℂ E)

theorem finite_control
    (h : ∀ {Z : Type} {l : Filter Z} (x : Z → E),
      (∀ i, SmallAt p l (fun z ↦ R i (x z))) →
      (∀ j, Limited p l (fun z ↦ F j (x z))) →
      ∀ j, SmallAt p l (fun z ↦ F j (x z))) (j : β) :
    Dominated (fun U ↦ U ∈ Set.range R) p (fun x ↦ p (F j x)) := by
  let f (x : E) := ∑ k, p (F k x)
  have hf (c : ℂ) (x : E) : f (c • x) = ‖c‖ * f x := by
    simp only [f,map_smul,map_smul_eq_mul,Finset.mul_sum]
  have hs (k) (x : E) : p (F k x) ≤ f x :=
    Finset.single_le_sum (f := fun i ↦ p (F i x))
      (fun _ _ ↦ apply_nonneg p _) (Finset.mem_univ k)
  apply Dominated.mono (f := f) _ (hs j)
  by_contra hn
  obtain ⟨y,hy,he⟩ := normalized_net R p f hf hn
  have hk := h (l := atTop) y he (fun k ↦
    ⟨1,one_pos.le,Eventually.of_forall fun z ↦ (hs k (y z)).trans_eq (hy z)⟩)
  have ht : Tendsto (fun z ↦ f (y z)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k _ ↦ show Tendsto _ _ _ from hk k)
  simp only [hy] at ht
  exact zero_ne_one (tendsto_nhds_unique ht tendsto_const_nhds)

end BMSZ.Howe.Moderate
