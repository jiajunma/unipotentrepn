import CombUnipotent.Theory.GoodIntegralPlaneSubgroups
import CombUnipotent.Theory.GoodIntegralProduct

/-! # Products of one-parameter subgroups with prescribed two-piece derivative -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Filter Topology
open scoped Classical

namespace Directional

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous right inverse for addition, without imposing a trivial intersection. -/
theorem sum_sections {V P K : Submodule ℝ E} (h : V = P ⊔ K) :
    ∃ p : V →L[ℝ] P, ∃ k : V →L[ℝ] K,
      P.subtypeL.comp p + K.subtypeL.comp k = V.subtypeL := by
  let f := P.subtype.coprod K.subtype
  have hf (x : P × K) : f x ∈ V := by
    rw [h]
    exact Submodule.mem_sup.mpr ⟨_,x.1.property,_,x.2.property,rfl⟩
  let F := f.codRestrict V hf
  have hF : Function.Surjective F := by
    intro v
    have hv : v.val ∈ P ⊔ K := le_of_eq h v.property
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hv
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext he⟩
  obtain ⟨g,hg⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  refine ⟨(ContinuousLinearMap.fst ℝ P K).comp g.toContinuousLinearMap,
    (ContinuousLinearMap.snd ℝ P K).comp g.toContinuousLinearMap,?_⟩
  exact ContinuousLinearMap.ext fun v ↦ congrArg Subtype.val (LinearMap.congr_fun hg v)

variable {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
theorem product_comp {u : V → G} (hu : Extension.Product {d | Direction d} u)
    (f : E →L[ℝ] V) : Extension.Product {d | Direction d} (u ∘ f) := by
  induction hu with
  | unit => exact Extension.Product.unit
  | step _ hd hv a ih => exact ih.step hd hv (a.comp f)

variable [IsTopologicalGroup G] [T1Space G]

theorem word_comp (T : G →* (E →L[ℝ] E)) (P : Submodule ℝ (E →L[ℝ] E))
    (hT : IsProperMap T) (hk : {g | T g = 1}.Finite)
    (he : ∀ X ∈ P, ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Set.range T)
    (f : V →L[ℝ] P) :
    ∃ u : V → G, Extension.Product {d | Direction d} u ∧
      HasStrictFDerivAt (T ∘ u) (P.subtypeL.comp f) 0 := by
  obtain ⟨u,hu,hd⟩ := OneParam.word T P hT.isClosedMap hk he
  rw [OneParam.all T hT.continuous] at hu
  refine ⟨u ∘ f,product_comp hu f,?_⟩
  have hd' : HasStrictFDerivAt (T ∘ u) P.subtypeL (f 0) := by rwa [map_zero]
  exact hd'.comp 0 f.hasStrictFDerivAt

end Directional

end BMSZ.Theory.GoodIntegral
