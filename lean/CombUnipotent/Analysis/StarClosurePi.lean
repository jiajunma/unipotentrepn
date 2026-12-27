import CombUnipotent.Analysis.StarClosureExchange

/-!
# Finite sums on the uncompleted factor

Tensor a given decomposition of the original factor and compute every
coordinate of the induced equivalence, including the empty sum.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open CompletedTensor

variable {ι E W G : Type*} {U : ι → Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, TopologicalSpace (U i)]

def coordinate (e : W ≃L[ℂ] (∀ i, U i)) (i : ι) : W →L[ℂ] U i :=
  (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap

theorem tensor_pi [Fintype ι] (e : W ≃L[ℂ] (∀ i, U i)) :
    ∃ d : CompletedTensor E W ≃L[ℂ] (∀ i, CompletedTensor E (U i)),
      ∀ z i, d z i = map (ContinuousLinearMap.id ℂ E) (coordinate e i) z := by
  classical
  let u := ContinuousLinearMap.id ℂ E
  let f := fun i ↦ map u (coordinate e i)
  let s := fun i ↦ e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ U i)
  let g := fun i ↦ map u (s i)
  let l := ContinuousLinearMap.pi f
  let m := ∑ i, (g i).comp (ContinuousLinearMap.proj i)
  have hl : m.comp l = .id ℂ _ := by
    refine CompletedTensor.ext _ _ fun x y ↦ ?_
    have ht : ∑ i, pureTensor x (s i (e y i)) = pureTensor x y := by
      change ∑ i, pure x (s i (e y i)) = pure x y
      rw [← map_sum]
      simp only [s,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.single_apply,← map_sum,Finset.univ_sum_single,
        ContinuousLinearEquiv.symm_apply_apply]
    simpa [m,l,f,g,coordinate,u] using ht
  have hg (i) : (f i).comp (g i) = .id ℂ _ := by
    refine CompletedTensor.ext _ _ fun x y ↦ ?_
    simp [f,g,s,u,coordinate]
  have hn (i j) (hij : i ≠ j) : (f i).comp (g j) = 0 := by
    refine CompletedTensor.ext _ _ fun x y ↦ ?_
    simp [f,g,s,u,coordinate,Pi.single_eq_of_ne hij]
    simp [pureTensor]
  have hr : l.comp m = .id ℂ _ := by
    ext z i
    change f i (m z) = z i
    rw [show m z = ∑ j, g j (z j) by simp [m],map_sum,
      Finset.sum_eq_single i]
    · exact DFunLike.congr_fun (hg i) _
    · intro j _ hj
      exact DFunLike.congr_fun (hn i j hj.symm) _
    · simp
  exact ⟨⟨LinearEquiv.ofLinearMap l.toLinearMap m.toLinearMap
    (congrArg ContinuousLinearMap.toLinearMap hr)
    (congrArg ContinuousLinearMap.toLinearMap hl),l.continuous,m.continuous⟩,
    fun _ _ ↦ rfl⟩

theorem tensor_coinvariant_split [Fintype ι] (e : W ≃L[ℂ] (∀ i, U i))
    (π : G → E →L[ℂ] E) (a : G → W →L[ℂ] W)
    (r : ∀ i, G → U i →L[ℂ] U i) (he : ∀ g w i, e (a g w) i = r i g (e w i)) :
    ∃ d : (CompletedTensor E W ⧸ relations (fun g ↦ map (π g) (a g))) ≃L[ℂ]
        (∀ i, CompletedTensor E (U i) ⧸ relations (fun g ↦ map (π g) (r i g))),
      ∀ x w i, d ((relations (fun g ↦ map (π g) (a g))).mkQ (pureTensor x w)) i =
        (relations (fun g ↦ map (π g) (r i g))).mkQ (pureTensor x (e w i)) := by
  obtain ⟨d,hd⟩ := tensor_pi (E := E) e
  have hi (g : G) (z) (i : ι) : d (map (π g) (a g) z) i = map (π g) (r i g) (d z i) := by
    rw [hd,hd]
    let f := map (ContinuousLinearMap.id ℂ E) (coordinate e i)
    have hu : f.comp (map (π g) (a g)) = (map (π g) (r i g)).comp f :=
      CompletedTensor.ext _ _ (fun x w ↦ by simp [f,coordinate,he])
    exact DFunLike.congr_fun hu z
  obtain ⟨l,hl⟩ := coinvariant_split d (fun g ↦ map (π g) (a g))
    (fun i g ↦ map (π g) (r i g)) hi
  refine ⟨l,fun x w i ↦ ?_⟩
  rw [hl,hd,CompletedTensor.map_pure]
  rfl

end BMSZ.Analysis.StarExact
