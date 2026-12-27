import CombUnipotent.Analysis.FormCompletion

/-! # The completed projective tensor product used in the coefficient integrals -/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace Filter Topology
open scoped TensorProduct

/-- The algebraic tensor with its own topology, before separation and completion. -/
def Projective (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] :=
  E ⊗[ℂ] F

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

namespace Projective

instance : AddCommGroup (Projective E F) := inferInstanceAs (AddCommGroup (E ⊗[ℂ] F))

instance : Module ℂ (Projective E F) := inferInstanceAs (Module ℂ (E ⊗[ℂ] F))

/-- The simple tensor as a bilinear map. -/
def elementary : E →ₗ[ℂ] F →ₗ[ℂ] Projective E F := TensorProduct.mk ℂ E F

variable [TopologicalSpace E] [TopologicalSpace F]

abbrev Index (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :=
  {p : Seminorm ℂ E // Continuous p}

def family (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace E] [TopologicalSpace F] :
    SeminormFamily ℂ (Projective E F) (Index E × Index F) :=
  fun i ↦ projective i.1.1 i.2.1

instance : UniformSpace (Projective E F) :=
  let : TopologicalSpace (Projective E F) := (family E F).moduleFilterBasis.topology
  let : IsTopologicalAddGroup (Projective E F) :=
    (show WithSeminorms (family E F) from ⟨rfl⟩).isTopologicalAddGroup
  IsTopologicalAddGroup.rightUniformSpace _

theorem topology : WithSeminorms (family E F) := ⟨rfl⟩

instance : IsUniformAddGroup (Projective E F) :=
  let : IsTopologicalAddGroup (Projective E F) := topology.isTopologicalAddGroup
  isUniformAddGroup_of_addCommGroup

instance : ContinuousSMul ℂ (Projective E F) := topology.continuousSMul

private theorem unif_const (X : Type*) [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℂ X] : UniformContinuousConstSMul ℂ X :=
  ⟨fun c ↦
    let L : X →+ X := ⟨⟨fun x ↦ c • x, smul_zero c⟩, smul_add c⟩
    uniformContinuous_of_continuousAt_zero L (continuous_const_smul (T := X) c).continuousAt⟩

instance : UniformContinuousConstSMul ℂ (Projective E F) := unif_const _

def gauge (p : Seminorm ℂ E) (q : Seminorm ℂ F) : Seminorm ℂ (Projective E F) :=
  projective p q

/-- Each of the original projective seminorms is continuous. -/
theorem continuous_projective {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    (hp : Continuous p) (hq : Continuous q) :
    Continuous (gauge p q) :=
  topology.continuous_seminorm (⟨p, hp⟩, ⟨q, hq⟩)

theorem continuous_elementary [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    Continuous fun z : E × F ↦ elementary z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, topology.tendsto_nhds]
  rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ε hε
  let g := fun w : E × F ↦ p (w.1 - z.1) * q w.2 + p z.1 * q (w.2 - z.2)
  have hg : Continuous g :=
    ((hp.comp (continuous_fst.sub continuous_const)).mul (hq.comp continuous_snd)).add
      (continuous_const.mul (hq.comp (continuous_snd.sub continuous_const)))
  have hz : g z = 0 := by simp [g]
  filter_upwards [hg.continuousAt.eventually (gt_mem_nhds (hz ▸ hε : g z < ε))] with w hw
  have he : elementary w.1 w.2 - elementary z.1 z.2 =
      elementary (w.1 - z.1) w.2 + elementary z.1 (w.2 - z.2) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [he]
  exact lt_of_le_of_lt ((map_add_le_add _ _ _).trans
    (add_le_add (projective_tmul p q _ _) (projective_tmul p q _ _))) hw

end Projective

/-- Hausdorff completion, including the case of nonseparated factors. -/
abbrev CompletedTensor (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace E] [TopologicalSpace F] := Completion (Projective E F)

variable [TopologicalSpace E] [TopologicalSpace F]

def pureTensor (x : E) (y : F) : CompletedTensor E F := Projective.elementary x y

theorem continuous_pureTensor [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    Continuous fun z : E × F ↦ pureTensor z.1 z.2 :=
  (Completion.continuous_coe (Projective E F)).comp Projective.continuous_elementary

end BMSZ.Analysis
