import CombUnipotent.LeviExtension.CompactModelTranslation

/-! # Compact action on the overlapping tensor space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Analysis Analysis.StarExact.Decay
open WavefrontRow.Incidence.Germs
open scoped TensorProduct

variable {G U S E : Type} [Group G] [Group U] [Group S] [TopologicalSpace U]
    [IsTopologicalGroup U] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    {K : Subgroup U} {L : Subgroup G} {ι : G →* U} {η : S →* U} {θ : S → ℂ}
    {π : G →* (E →L[ℂ] E)}

theorem sectionTensor_translate (k : K)
    (t : compactCoefficients K ℂ ⊗[ℂ]
      finiteSpace L.subtype (InducedUnitary.operators (action π))) (l : K) :
    sectionTensor K (action π) L.subtype
      (tensorTranslation _ k t) l = sectionTensor K (action π) L.subtype t (l*k) :=
  congrArg Subtype.val (tensorTranslation_apply k t l)

theorem chartInvariants_stable (k : K) (t : chartInvariants K ι η θ π L) :
    tensorTranslation _ k t.val ∈ chartInvariants K ι η θ π L := by
  apply (chartInvariants_iff _).mpr
  intro g s a h x
  rw [sectionTensor_translate,sectionTensor_translate,mul_assoc]
  exact (chartInvariants_iff _).mp t.prop g s a h _

/-- Translation on just the first factor of the invariant tensor product,
independently of any realization by smooth sections. -/
def chartAction (K : Subgroup U) (ι : G →* U) (η : S →* U)
    (θ : S → ℂ) (π : G →* (E →L[ℂ] E)) (L : Subgroup G) :
    K →* Module.End ℂ (chartInvariants K ι η θ π L) where
  toFun k := (tensorTranslation _ k).restrict (fun t h ↦ chartInvariants_stable k ⟨t,h⟩)
  map_one' := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    apply sectionTensor_injective K (action π) L.subtype
    funext k
    change sectionTensor K (action π) L.subtype (tensorTranslation _ (1 : K) t.val) k =
      sectionTensor K (action π) L.subtype t.val k
    rw [sectionTensor_translate,mul_one]
  map_mul' k l := by
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    apply sectionTensor_injective K (action π) L.subtype
    funext x
    change sectionTensor K (action π) L.subtype (tensorTranslation _ (k*l) t.val) x =
      sectionTensor K (action π) L.subtype (tensorTranslation _ k (tensorTranslation _ l t.val)) x
    rw [sectionTensor_translate,sectionTensor_translate,sectionTensor_translate,mul_assoc]

theorem chartAction_apply (k : K) (t : chartInvariants K ι η θ π L) (l : K) :
    sectionTensor K (action π) L.subtype (chartAction K ι η θ π L k t).val l =
      sectionTensor K (action π) L.subtype t.val (l*k) :=
  sectionTensor_translate k t.val l

open SectionTen.HarishChandra

variable {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] {r : U →* (W →L[ℂ] W)}

/-- Pointwise covariance is equivalent to a compact intertwiner. -/
theorem chartAction_iff (e : finiteSpace K.subtype r ≃ₗ[ℂ] chartInvariants K ι η θ π L) :
    (∀ k x, e (compactPart K.subtype r k x) = chartAction K ι η θ π L k (e x)) ↔
      ∀ (x : finiteSpace K.subtype r) (k l : K),
        sectionTensor K (action π) L.subtype
          (e ⟨r k x.val,compact_stable k x.val x.prop⟩).val l =
        sectionTensor K (action π) L.subtype (e x).val (l*k) := by
  constructor
  · intro h x k l
    change sectionTensor K (action π) L.subtype (e (compactPart K.subtype r k x)).val l = _
    rw [h,chartAction_apply]
  · intro h k x
    apply Subtype.ext
    apply sectionTensor_injective K (action π) L.subtype
    funext l
    rw [chartAction_apply]
    exact h x k l

end BMSZ.Theory.LeviExtension
