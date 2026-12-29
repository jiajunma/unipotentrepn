import CombUnipotent.LeviExtension.CompactModelTensor

/-! # Finite coefficient expansion in the given inducing space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Module
open scoped Classical TensorProduct

variable {L V : Type} [Group L] [TopologicalSpace L]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

/-- Restricting the codomain preserves finiteness of the orbit span.
A linear extension is needed only on the underlying vector spaces. -/
theorem compactCoefficients_codRestrict {f : L → V} (h : f ∈ compactCoefficients L V)
    (P : Submodule ℂ V) (hp : ∀ k, f k ∈ P) :
    (fun k ↦ (⟨f k,hp k⟩ : P)) ∈ compactCoefficients L P := by
  obtain ⟨cf,U,fu,hu⟩ := h
  obtain ⟨p,e⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  let g : (L → V) →ₗ[ℂ] (L → P) := LinearMap.pi fun k ↦ p.comp (LinearMap.proj k)
  refine ⟨cf.subtype_mk _,U.map g,Module.Finite.map _ _,fun k ↦ ⟨_,hu k,?_⟩⟩
  funext l
  exact LinearMap.congr_fun e (⟨f (l*k),hp _⟩ : P)

variable [T2Space V]

/-- The coefficient formula uses a basis of a finite-dimensional
space of values. The ambient coefficient module may be infinite. -/
theorem compactTensor_surjective {f : L → V} (h : f ∈ compactCoefficients L V) :
    ∃ t, compactTensor L V t = f := by
  obtain ⟨P,hP,hp⟩ := compactCoefficients_value h
  let b := finBasis ℂ P
  let F : L → P := fun k ↦ ⟨f k,hp k⟩
  have hF : F ∈ compactCoefficients L P := compactCoefficients_codRestrict h P hp
  let c : Fin (finrank ℂ P) → compactCoefficients L ℂ :=
    fun i ↦ ⟨b.coord i ∘ F,compactCoefficients_map hF (b.coord i).toContinuousLinearMap⟩
  refine ⟨∑ i, (c i) ⊗ₜ[ℂ] (b i).val,?_⟩
  funext l
  rw [map_sum,Finset.sum_apply]
  simp only [compactTensor_pure]
  have e := congrArg P.subtype (b.sum_repr (F l))
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e

def compactTensorEquiv (L V : Type) [Group L] [TopologicalSpace L]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] :
    compactCoefficients L ℂ ⊗[ℂ] V ≃ₗ[ℂ] compactCoefficients L V := by
  refine LinearEquiv.ofBijective
    ((compactTensor L V).codRestrict _ compactTensor_mem) ⟨?_,?_⟩
  · intro x y e
    exact compactTensor_injective L V (congrArg Subtype.val e)
  · intro f
    obtain ⟨t,e⟩ := compactTensor_surjective f.prop
    exact ⟨t,Subtype.ext e⟩

end BMSZ.Theory.LeviExtension
