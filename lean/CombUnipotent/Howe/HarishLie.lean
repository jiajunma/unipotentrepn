import CombUnipotent.Howe.HarishColumns
import CombUnipotent.Theory.JAMSLinearModel
import CombUnipotent.Theory.JAMSProjected

/-! # Transport of all skew generators and the enveloping algebra -/

noncomputable section
namespace BMSZ.Howe.JointTest.Adaptation
open Module BMSZ.Theory.Paper.JAMS BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open Orbit Orbit.Levi Counting.Continuation BMSZ.Theory.Annihilator
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}
  {n : ℕ} {f : Family} (b : Adaptation P n f)

open UniversalEnvelopingAlgebra BMSZ.AC.Symbols

def matrixAxis : matrixLie P →ₗ⁅ℂ⁆ f.Lie n where
  toLinearMap :=
    { toFun := fun X ↦ ⟨b.columns X.val,(b.columns_skew X.val).mpr X.prop⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add b.columns X.val Y.val)
      map_smul' := fun r X ↦ Subtype.ext (map_smul b.columns r X.val) }
  map_lie' := by
    intro X Y
    apply Subtype.ext
    change b.columns (X.val * Y.val - Y.val * X.val) =
      b.columns X.val * b.columns Y.val - b.columns Y.val * b.columns X.val
    rw [map_sub,map_mul,map_mul]

theorem matrixAxis_bijective : Function.Bijective b.matrixAxis := by
  constructor
  · intro X Y h
    exact Subtype.ext (b.columns.injective (congrArg Subtype.val h))
  · intro Y
    let X := b.columns.symm Y.val
    have he : b.columns X = Y.val := b.columns.apply_symm_apply _
    refine ⟨⟨X,(b.columns_skew X).mp ?_⟩,Subtype.ext he⟩
    rw [he]
    exact Y.prop

theorem matrixAxis_read (X : matrixLie P) :
    (b.matrixAxis X).val = b.entry X.val := rfl

def columnEnvelope : algebra P ≃ₐ[ℂ] f.U n :=
  Family.envelopingEquiv (LieEquiv.ofBijective b.matrixAxis b.matrixAxis_bijective)

theorem columnEnvelope_gen (X : matrixLie P) :
    b.columnEnvelope (ι ℂ X) = ι ℂ (b.matrixAxis X) :=
  Family.extendLie_gen (LieEquiv.ofBijective b.matrixAxis b.matrixAxis_bijective) X

end BMSZ.Howe.JointTest.Adaptation
