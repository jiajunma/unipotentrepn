import CombUnipotent.Analysis.StarClosureFull

/-!
# The finite sum at k−2 from the original factor decomposition

Only the equivariant decomposition in Lemma 7.9(d) and commutation of
the two actions on each oscillator are used to identify this source.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact

variable {ι E W G : Type*} [Fintype ι] {F J H : ι → Type*}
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
  (a : ∀ i, G → F i →L[ℂ] F i) (b : ∀ i, H i → F i →L[ℂ] F i)
  (c : ∀ i, H i → J i →L[ℂ] J i)
  (hc : ∀ i g h x, a i g (b i h x) = b i h (a i g x))

/-- Formula on original vectors in every summand. In particular this
includes an empty indexing type, with no choice of nonzero component. -/
theorem source_k_minus_two_factors (e : W ≃L[ℂ] (∀ i, Full (diagonal (b i) (c i))))
    (he : ∀ g w i, e (ρ g w) i = small (a i) (b i) (c i) (hc i) g (e w i)) :
    ∃ d : Full (diagonal π ρ) ≃L[ℂ]
      (∀ i, Full (diagonal (first π (a i) (b i) (hc i)) (c i))),
      ∀ x w i y z, e w i = proj (diagonal (b i) (c i)) (pureTensor y z) →
        d (proj (diagonal π ρ) (pureTensor x w)) i =
        proj (diagonal (first π (a i) (b i) (hc i)) (c i))
          (pureTensor (proj (diagonal π (a i)) (pureTensor x y)) z) := by
  let r := fun i ↦ small (a i) (b i) (c i) (hc i)
  obtain ⟨l,hl⟩ := tensor_coinvariant_split e π ρ r he
  choose L hL using fun i ↦ full_exchange π (a i) (b i) (c i) (hc i)
  refine ⟨l.trans (ContinuousLinearEquiv.piCongrRight L),fun x w i y z hw ↦ ?_⟩
  change L i (l ((relations _).mkQ (pureTensor x w)) i) = _
  rw [hl,hw]
  exact hL i x y z

end BMSZ.Analysis.StarExact
