import CombUnipotent.Analysis.StarExactSum

/-!
# The finite sum of the k−2 sources

The first group acts on the third tensor space. The other group in
each summand can depend on the signature. We compute the Hausdorff
coinvariants before passing to the smaller quotient J.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact

variable {E W G : Type*} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [ContinuousConstSMul ℂ W]

theorem map_relations {a : G → E →L[ℂ] E} {b : G → W →L[ℂ] W}
    (f : E →L[ℂ] W) (h : ∀ g x, f (a g x) = b g (f x)) :
    relations a ≤ (relations b).comap f.toLinearMap := by
  apply Submodule.topologicalClosure_minimal _ _ ((relations_closed b).preimage f.continuous)
  rw [Submodule.span_le]
  rintro _ ⟨g,x,rfl⟩
  change f (a g x - x) ∈ relations b
  rw [map_sub,h]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,f x,rfl⟩)

variable {ι : Type*} [Fintype ι] {U : ι → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, TopologicalSpace (U i)] [∀ i, IsTopologicalAddGroup (U i)]
  [∀ i, ContinuousConstSMul ℂ (U i)]

theorem coinvariant_split (e : E ≃L[ℂ] (∀ i, U i)) (a : G → E →L[ℂ] E)
    (r : ∀ i, G → U i →L[ℂ] U i)
    (he : ∀ g x i, e (a g x) i = r i g (e x i)) :
    ∃ d : (E ⧸ relations a) ≃L[ℂ] (∀ i, U i ⧸ relations (r i)),
      ∀ x i, d ((relations a).mkQ x) i = (relations (r i)).mkQ (e x i) := by
  classical
  apply quotient_split e _ _
  intro x
  constructor
  · intro h i
    let f := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    exact map_relations (a := a) (b := r i) f (fun g x ↦ he g x i) h
  · intro h
    have hr (i : ι) : e.symm (Pi.single i (e x i)) ∈ relations a := by
      let f := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ U i)
      have hi (g : G) (u : U i) : f (r i g u) = a g (f u) := by
        apply e.injective
        funext j
        change e (e.symm (Pi.single i (r i g u))) j =
          e (a g (e.symm (Pi.single i u))) j
        rw [he,e.apply_symm_apply,e.apply_symm_apply]
        by_cases hji : j = i
        · subst j; simp
        · rw [Pi.single_eq_of_ne hji,Pi.single_eq_of_ne hji,map_zero]
      exact map_relations f hi (h i)
    have hsum := Submodule.sum_mem (relations a) (t := Finset.univ) (fun i _ ↦ hr i)
    rw [← map_sum,Finset.univ_sum_single,e.symm_apply_apply] at hsum
    exact hsum

variable {P Z H : ι → Type*}
  [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)]
  [∀ i, TopologicalSpace (P i)] [∀ i, IsTopologicalAddGroup (P i)]
  [∀ i, ContinuousConstSMul ℂ (P i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)]
  [∀ i, TopologicalSpace (Z i)] [∀ i, IsTopologicalAddGroup (Z i)]
  [∀ i, ContinuousConstSMul ℂ (Z i)]

/-- In (7.12d), U i is the tensor with the Rallis quotient. Z i is the
other first-stage tensor, obtained by taking the input-group coinvariants.
The target is the finite sum of the full double lifts, with checked theta. -/
theorem source_k_minus_two (e : E ≃L[ℂ] (∀ i, U i)) (a : G → E →L[ℂ] E)
    (r : ∀ i, G → U i →L[ℂ] U i)
    (he : ∀ g x i, e (a g x) i = r i g (e x i))
    {b : ∀ i, H i → P i →L[ℂ] P i} {c : ∀ i, G → P i →L[ℂ] P i}
    {q : ∀ i, P i →L[ℂ] U i} {p : ∀ i, P i →L[ℂ] Z i}
    {s : ∀ i, H i → Z i →L[ℂ] Z i}
    (d : ∀ i, Stage (b i) (c i) (q i) (r i))
    (d' : ∀ i, Stage (c i) (b i) (p i) (s i)) :
    ∃ f : (E ⧸ relations a) ≃L[ℂ] (∀ i, Z i ⧸ relations (s i)),
      ∀ x i u, e x i = q i u → f ((relations a).mkQ x) i = (relations (s i)).mkQ (p i u) := by
  obtain ⟨l,hl⟩ := coinvariant_split e a r he
  choose L hL using fun i ↦ exchange (d i) (d' i)
  refine ⟨l.trans (ContinuousLinearEquiv.piCongrRight L),fun x i u hx ↦ ?_⟩
  change L i (l ((relations a).mkQ x) i) = _
  rw [hl,hx,hL]

end BMSZ.Analysis.StarExact
