import CombUnipotent.LeviExtension.CompactModelRange
import CombUnipotent.LeviExtension.CompactModelInvariants
import CombUnipotent.Theory.OperatorAction

/-! # Tensor form of the full chart transformation law -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Analysis.StarExact.Decay

variable {G U S E : Type} [Group G] [Group U] [Group S] [TopologicalSpace U]
    [IsTopologicalGroup U] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]

open WavefrontRow.Incidence.Germs InducedUnitary
open scoped TensorProduct

variable {L : Subgroup G}

def chartInvariants (K : Subgroup U) (ι : G →* U) (η : S →* U)
    (θ : S → ℂ) (π : G →* (E →L[ℂ] E)) (L : Subgroup G) :=
  (chartModule K.subtype ι η θ π).comap (sectionTensor K (action π) L.subtype)

variable {K : Subgroup U} {ι : G →* U} {η : S →* U} {θ : S → ℂ}
    {π : G →* (E →L[ℂ] E)}

omit [IsTopologicalGroup U] in
theorem chartInvariants_iff
    (t : compactCoefficients K ℂ ⊗[ℂ] finiteSpace L.subtype π) :
    t ∈ chartInvariants K ι η θ π L ↔
    ∀ g s k, ι g * η s = K.subtype k → ∀ x,
      sectionTensor K (action π) L.subtype t (k*x) =
        θ s • π g (sectionTensor K (action π) L.subtype t x) := by
  refine ⟨fun h ↦ h.2,fun h ↦ ⟨?_,h⟩⟩
  exact compactCoefficients_map (compactTensor_mem t) (finiteSpace L.subtype π).subtypeL

def chartTensor (K : Subgroup U) (ι : G →* U) (η : S →* U)
    (θ : S → ℂ) (π : G →* (E →L[ℂ] E)) (L : Subgroup G) :
    chartInvariants K ι η θ π L →ₗ[ℂ] chartModule K.subtype ι η θ π :=
  ((sectionTensor K (action π) L.subtype).comp
    (chartInvariants K ι η θ π L).subtype).codRestrict _ fun t ↦ t.prop

theorem chartTensor_bijective (hθ : θ 1 = 1) (hi : ∀ l : L, ι l ∈ K) :
    Function.Bijective (chartTensor K ι η θ π L) := by
  refine ⟨fun _ _ e ↦ Subtype.ext (sectionTensor_injective K (action π) L.subtype
    (congrArg Subtype.val e)),?_⟩
  intro f
  have hv (k) : f.val k ∈ finiteSpace L.subtype π := by
    obtain ⟨Z,hZ,hz⟩ := compactCoefficients_value f.prop.1
    apply Submodule.finiteDimensional_of_le (S₂ := Z)
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    have e := f.prop.2 l 1 ⟨ι l,hi l⟩ (by rw [map_one,mul_one]; rfl) k
    rw [hθ,one_smul] at e
    change π l (f.val k) ∈ Z
    rw [← e]
    exact hz _
  obtain ⟨t,h⟩ := compactTensor_surjective (compactCoefficients_codRestrict f.prop.1 _ hv)
  have he : sectionTensor K (action π) L.subtype t = f.val :=
    funext fun k ↦ congrArg Subtype.val (congrFun h k)
  have ht : t ∈ chartInvariants K ι η θ π L := by
    change sectionTensor K (action π) L.subtype t ∈ chartModule K.subtype ι η θ π
    rw [he]
    exact f.prop
  exact ⟨⟨t,ht⟩,Subtype.ext he⟩

end BMSZ.Theory.LeviExtension
