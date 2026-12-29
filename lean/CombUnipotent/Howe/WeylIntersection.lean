import CombUnipotent.Howe.WeylOpposite

/-!
# Equality of both full invariant images in the oscillator

This gives the two image inclusions of the center comparison for
the quadratic maps on any nontrivial model of the oscillator.
There is no rank inequality in this part of the argument.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

open BMSZ.AC BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator
open BMSZ.Counting.Continuation UniversalEnvelopingAlgebra
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ)

open AC.Isometry CenterImage
variable [Nontrivial X]

theorem invariant_intersection :
    (fullInvariants P).map (targetWeyl hd h) =
      (targetWeyl hd h).range ⊓ (sourceWeyl hd h).range ∧
    (fullInvariants Q).map (sourceWeyl hd h) =
      (targetWeyl hd h).range ⊓ (sourceWeyl hd h).range := by
  constructor
  · apply le_antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨AlgHom.mem_range_self _ _,invariant_target hd h hu⟩
    rintro _ ⟨⟨u,rfl⟩,⟨v,e⟩⟩
    obtain ⟨t,ht,e',_⟩ := invariant_lift (targetWeyl hd h).toLinearMap u
      (joint_constancy hd h u v e.symm).1
    exact ⟨t,ht,e'⟩
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨invariant_source hd h hv,AlgHom.mem_range_self _ _⟩
  rintro _ ⟨⟨u,e⟩,⟨v,rfl⟩⟩
  obtain ⟨t,ht,e',_⟩ := invariant_lift (sourceWeyl hd h).toLinearMap v
    (joint_constancy hd h u v e).2
  exact ⟨t,ht,e'⟩

theorem invariant_images :
    (fullInvariants P).map (targetWeyl hd h) =
      (fullInvariants Q).map (sourceWeyl hd h) :=
  (invariant_intersection hd h).1.trans (invariant_intersection hd h).2.symm

end BMSZ.Howe
