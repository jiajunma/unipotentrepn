import CombUnipotent.Howe.VacuumAverage
import CombUnipotent.Howe.VacuumContinuous

/-!
# The two character spaces in a smooth theta lift

Evaluation on the oscillator vacuum lands in the target character
space and factors through the projection onto the inverse source type.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic Heisenberg
open BMSZ.Analysis.SectionTen.Moment VacuumCriterion
attribute [local instance] dk_compact dk_count dk_open dk_finite dk_right dk_left

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

def vacuumSource (P : SchrödingerPair S A) (π : A.G →* (V →L[ℂ] V)) : Submodule ℂ V where
  carrier := {x | ∀ k : A.native.K, π k.val⁻¹ x = P.sourceCharacter k • x}
  zero_mem' := fun k ↦ by rw [map_zero,smul_zero]
  add_mem' := fun {x y} hx hy k ↦ by rw [map_add,hx k,hy k,smul_add]
  smul_mem' := fun c x hx k ↦ by rw [map_smul,hx k,smul_comm]

def vacuumTarget (P : SchrödingerPair S A) (σ : S.G →* (V →L[ℂ] V)) : Submodule ℂ V where
  carrier := {y | ∀ k : S.native.K, σ k.val y = P.targetCharacter k • y}
  zero_mem' := fun k ↦ by rw [map_zero,smul_zero]
  add_mem' := fun {x y} hx hy k ↦ by rw [map_add,hx k,hy k,smul_add]
  smul_mem' := fun c x hx k ↦ by rw [map_smul,hx k,smul_comm]

variable {X : Action A.G} {Y : Action S.G} (b : P.smoothPair.Joint X Y)

theorem vacuum_image (x : X.V) :
    b.B x (Vacuum.vector P.dim) ∈ P.vacuumTarget (operators Y) := by
  intro k
  have he : b.B x ((P.ω.atPoint (k.val,1)).op (Vacuum.vector P.dim)) =
      Y.act k.val (b.B x (Vacuum.vector P.dim)) := b.target_act k.val x _
  change Y.act k.val (b.B x _) = _
  rw [← he,P.target_character_action]
  exact map_smul (b.B x) _ _

theorem vacuum_preimage (hx : CasselmanWallach P.source (operators X))
    (hy : SmoothModerate S (operators Y)) (x : X.V) :
    ∃ x' ∈ P.vacuumSource (operators X),
      b.B x' (Vacuum.vector P.dim) = b.B x (Vacuum.vector P.dim) := by
  have := hx.poly
  have := hx.count
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := hx.complete
  let χ : A.native.K →* ℂ :=
    ⟨⟨fun k ↦ P.sourceCharacter k⁻¹,by simp⟩,fun k l ↦ by simp [mul_comm]⟩
  obtain ⟨p,ha,_,_,ht⟩ := average A.dk (χ := χ) (r := (operators X).comp A.native.K.subtype)
    (P.continuous_sourceCharacter.comp continuous_inv)
    (fun x ↦ (hx.strong x).comp continuous_subtypeVal)
  refine ⟨p x,?_,?_⟩
  · intro k
    have he : operators X k.val⁻¹ (p x) = P.sourceCharacter (k⁻¹)⁻¹ • p x := ha k⁻¹ x
    simpa only [inv_inv] using he
  let f : X.V →L[ℂ] Y.V := ⟨b.atVector (Vacuum.vector P.dim),b.continuous_left _⟩
  have := hy.poly
  have := Moment.separating (X := Y.V)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  refine ht (L.comp f) ?_ x
  intro k u
  let B : X.V →ₗ[ℂ] Model P.dim →ₗ[ℂ] Y.V := b.B
  have he : B u ((P.ω.atPoint (1,(k⁻¹).val)).op (Vacuum.vector P.dim)) =
      B (X.act (k⁻¹).val⁻¹ u) (Vacuum.vector P.dim) := b.source_act (k⁻¹).val u _
  rw [P.character_action,map_smul,Subgroup.coe_inv,inv_inv] at he
  change L (B (X.act k.val u) (Vacuum.vector P.dim)) = P.sourceCharacter k⁻¹ • L (B u (Vacuum.vector P.dim))
  rw [← he,map_smul]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
