import CombUnipotent.Howe.HarishLie

/-! # All components of the complex isometry group in the chosen basis -/

noncomputable section
namespace BMSZ.Howe.JointTest.Adaptation
open Module BMSZ.Theory.Paper.JAMS BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open Orbit Orbit.Levi Counting.Continuation BMSZ.Theory.Annihilator
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}
  {n : ℕ} {f : Family} (b : Adaptation P n f)

def isometryMatrix (g : P.isometryGroup) : f.fullGroup n := by
  have h : g.val.toLinearMap * g.val.symm.toLinearMap = (1 : End ℂ V) :=
    LinearMap.ext g.val.apply_symm_apply
  have k : g.val.symm.toLinearMap * g.val.toLinearMap = (1 : End ℂ V) :=
    LinearMap.ext g.val.symm_apply_apply
  refine ⟨⟨b.columns g.val.toLinearMap,b.columns g.val.symm.toLinearMap,?_,?_⟩,
    (b.columns_isometry g.val.toLinearMap).mpr g.prop⟩
  · rw [← map_mul,h,map_one]
  · rw [← map_mul,k,map_one]

theorem isometryMatrix_surjective : Function.Surjective b.isometryMatrix := by
  intro g
  let A := b.columns.symm g.val.val
  let B := b.columns.symm g.val.inv
  have h : A * B = 1 := by unfold A B; rw [← map_mul,g.val.val_inv,map_one]
  have k : B * A = 1 := by unfold A B; rw [← map_mul,g.val.inv_val,map_one]
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofLinearMap A B h k
  have he : b.columns A = g.val.val := b.columns.apply_symm_apply _
  have hg : e ∈ P.isometryGroup := by
    apply (b.columns_isometry A).mp
    rw [he]
    exact g.prop
  exact ⟨⟨e,hg⟩,Subtype.ext (Units.ext he)⟩

theorem matrixAxis_adjoint (g : P.isometryGroup) (X : matrixLie P) :
    b.matrixAxis (AC.Isometry.adjoint g X) =
      Family.onLie (b.isometryMatrix g) (b.matrixAxis X) := by
  apply Subtype.ext
  change b.columns (g.val.toLinearMap * X.val * g.val.symm.toLinearMap) =
    b.columns g.val.toLinearMap * b.columns X.val * b.columns g.val.symm.toLinearMap
  rw [map_mul,map_mul]

open UniversalEnvelopingAlgebra BMSZ.AC.Symbols

theorem columnEnvelope_twist (g : P.isometryGroup) (u : algebra P) :
    b.columnEnvelope (AC.Isometry.twist g u) =
      f.fullAction n (b.isometryMatrix g) (b.columnEnvelope u) := by
  have e : b.columnEnvelope.toAlgHom.comp (AC.Isometry.twist g).toAlgHom =
      (f.fullAction n (b.isometryMatrix g)).toAlgHom.comp b.columnEnvelope.toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change b.columnEnvelope (AC.Isometry.twist g (ι ℂ X)) =
      f.fullAction n (b.isometryMatrix g) (b.columnEnvelope (ι ℂ X))
    rw [AC.Isometry.twist_gen,columnEnvelope_gen,columnEnvelope_gen,matrixAxis_adjoint,
      Family.fullAction_gen]
  exact DFunLike.congr_fun e u

theorem columnEnvelope_fixed (u : algebra P) :
    b.columnEnvelope u ∈ f.invariants n ↔ ∀ g, AC.Isometry.twist g u = u := by
  constructor
  · intro h g
    apply b.columnEnvelope.injective
    rw [columnEnvelope_twist]
    exact h _
  · intro h g
    obtain ⟨g,rfl⟩ := b.isometryMatrix_surjective g
    rw [← columnEnvelope_twist,h]

end BMSZ.Howe.JointTest.Adaptation
