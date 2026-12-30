import CombUnipotent.AC.PairedAverage

/-! # The actual target letters, unit, filtration and symmetries -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe ClassicalSpace Analysis.SectionTen.Moment Fock
open Orbit Orbit.Levi Counting.Continuation Theory.Annihilator Symbols
open UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ) [Nontrivial X]

abbrev targetLetters :=
  (pbw P).V.map (targetIn hd h).toLinearMap

theorem target_moves (x : matrixLie P) :
    (weyl h).restrict.moves (targetIn hd h (ι ℂ x)) (Fock.lie x.val 0) := by
  rw [targetIn_gen]
  exact (weyl h).restricted_moves
    (weyl_moves h rfl (lie_mem hd x.prop Q.g.zero_mem)) (weyl_operator h _)

theorem source_moves (x : matrixLie Q) :
    (weyl h).restrict.moves (sourceIn hd h (ι ℂ x)) (Fock.lie 0 x.val) := by
  rw [sourceIn_gen]
  exact (weyl h).restricted_moves
    (weyl_moves h rfl (lie_mem hd P.g.zero_mem x.prop)) (weyl_operator h _)

theorem target_degree : targetLetters hd h ≤ (weyl h).restrict.piece 2 := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨c,x,rfl⟩ := word hu
  change targetIn hd h (c • 1 + ι ℂ x) ∈ _
  rw [map_add,map_smul,map_one]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ((weyl h).restrict.unit_mem _))
    ((weyl h).restrict.order_two (P.howeSpace Q hd).nondegenerate
      ((weyl h).restrict_full.ge trivial) (target_moves hd h x))

theorem source_degree :
    (pbw Q).V.map (sourceIn hd h).toLinearMap ≤ (weyl h).restrict.piece 2 := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨c,x,rfl⟩ := word hu
  change sourceIn hd h (c • 1 + ι ℂ x) ∈ _
  rw [map_add,map_smul,map_one]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ((weyl h).restrict.unit_mem _))
    ((weyl h).restrict.order_two (P.howeSpace Q hd).nondegenerate
      ((weyl h).restrict_full.ge trivial) (source_moves hd h x))

theorem target_unit : 1 ≤ targetLetters hd h :=
  Submodule.one_le.mpr ⟨1,Submodule.one_le.mp (pbw P).unit,map_one (targetIn hd h)⟩

theorem target_fixed :
    targetLetters hd h ≤ ((weyl h).restrict.fixed (rotations V Q)).toSubmodule := by
  rintro _ ⟨u,_,rfl⟩ _ ⟨g,rfl⟩ f hf
  exact (targetIn_natural hd h 1 g f hf u).trans (congrArg _ (Isometry.twist_one u))

end BMSZ.AC.IdealTransfer
