import CombUnipotent.Theory.WavefrontColumnOrbit

/-! # Finite-dimensional coefficient spaces from a good filtration and completeness -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

open Analysis.QuotientDual

variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SeparatingDual ℂ X] [T2Space X]
    [ContinuousSMul ℂ X] [FirstCountableTopology X] {K : Subgroup G}
    (π : G →* (X →L[ℂ] X))

theorem coefficients (hc : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _))
    (h : CountableTypes K.subtype π) (S : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ S] :
    ∃ Z : Submodule ℂ X, FiniteDimensional ℂ Z ∧
      ∀ x, (∀ L : X →L[ℂ] ℂ, (fun k : K ↦ L (π k.val x)) ∈ S) → x ∈ Z := by
  let f (L : X →L[ℂ] ℂ) : (Unit → X) →ₗ[ℂ] (K → ℂ) :=
    LinearMap.pi fun k : K ↦ (L.comp (π k.val)).toLinearMap.comp (LinearMap.proj ())
  let Y := ⨅ L, S.comap (f L)
  have he (x : Unit → X) :
      x ∈ Y ↔ ∀ L : X →L[ℂ] ℂ, (fun k : K ↦ L (π k.val (x ()))) ∈ S :=
    Submodule.mem_iInf (fun L ↦ S.comap (f L))
  have hy : IsClosed (Y : Set (Unit → X)) := by
    change IsClosed {x | x ∈ Y}
    simp only [he,Set.ofPred_forall]
    exact isClosed_iInter fun L ↦ S.isClosed_of_finiteDimensional.preimage
      (continuous_pi fun k ↦ L.continuous.comp ((π k.val).continuous.comp (continuous_apply ())))
  have := h.finite_tuple hc Y hy (fun y _ ↦ orbit π ((he _).mp y.prop))
  refine ⟨Y.map (LinearMap.proj ()),inferInstance,fun x hx ↦ ?_⟩
  exact ⟨fun _ ↦ x,(he _).mpr hx,rfl⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
