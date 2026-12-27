import CombUnipotent.Analysis.StarCompactThird
import CombUnipotent.Analysis.StarClosureAction

/-! # Equivariant splitting of the source of the map onto J -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {E W G D : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  (π : G → E →L[ℂ] E) (ρ : G → W →L[ℂ] W) (τ : D → W →L[ℂ] W)
  (hτ : ∀ k g w, τ k (ρ g w) = ρ g (τ k w))
open IntegralTests CompletedTensor
attribute [local instance] full_t2

section
variable {ι : Type*} [Fintype ι] {U : ι → Type*}
  [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)] [∀ j, TopologicalSpace (U j)]
  (a : ∀ j, G → U j →L[ℂ] U j) (b : ∀ j, D → U j →L[ℂ] U j)
  (hb : ∀ j k g x, b j k (a j g x) = a j g (b j k x))

theorem split_equivariant (e : W ≃L[ℂ] (∀ j, U j))
    (ha : ∀ g w j, e (ρ g w) j = a j g (e w j))
    (he : ∀ k w j, e (τ k w) j = b j k (e w j)) :
    ∃ d : Full (diagonal π ρ) ≃L[ℂ] (∀ j, Full (diagonal π (a j))),
      ∀ k w, d (second π ρ (τ k) (hτ k) w) =
        piAct (fun j k ↦ second π (a j) (b j k) (hb j k)) k (d w) := by
  obtain ⟨d,hd⟩ := tensor_coinvariant_split e π ρ a ha
  refine ⟨d,fun k z ↦ ?_⟩
  funext j
  let L : Full (diagonal π ρ) →L[ℂ] Full (diagonal π (a j)) :=
    (ContinuousLinearMap.proj j).comp d.toContinuousLinearMap
  have eq : L.comp (second π ρ (τ k) (hτ k)) = (second π (a j) (b j k) (hb j k)).comp L := by
    apply full_ext
    intro x w
    have h (u) : L (proj (diagonal π ρ) (pureTensor x u)) =
        proj (diagonal π (a j)) (pureTensor x (e u j)) := hd x u j
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,second_pure,h,h,
      second_pure,he]
  exact DFunLike.congr_fun eq z

end
end BMSZ.Analysis.StarExact
