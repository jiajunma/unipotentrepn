import CombUnipotent.Howe.WeylEnvelopes

/-!
# Invariant algebras as ranges of enveloping homomorphisms

The source and target of each symmetry are fixed throughout.
The generated subalgebra description is equivalent to the range
of the corresponding universal enveloping algebra map.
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

omit [FiniteDimensional ℂ V] in
theorem enveloping_range (P : ClassicalSpace V)
    (w : UniversalEnvelopingAlgebra ℂ (matrixLie P) →ₐ[ℂ] End ℂ X) :
    w.range = Algebra.adjoin ℂ (Set.range fun x : P.g ↦ w (ι ℂ (L := matrixLie P) x)) := by
  change w.range = Algebra.adjoin ℂ (Set.range (w ∘ ι ℂ (L := matrixLie P)))
  rw [Set.range_comp,← AlgHom.map_adjoin,AV.enveloping_generated]
  exact (Algebra.map_top w).symm

variable [Nontrivial X]

theorem targetWeyl_range :
    (targetWeyl hd h).range = (weyl h).fixedInside ((Isometry.positive Q).postHowe V) := by
  rw [enveloping_range]
  symm
  refine P.pre_image Q hd _ _ ?_ ?_
  · intro x
    erw [targetWeyl_gen]
    exact weyl_operator h _
  intro x
  erw [targetWeyl_gen]
  have he : P.preLie W x = Fock.lie x.val 0 := Schrodinger.pushTarget_eq _
  erw [he]
  exact weyl_moves h rfl (lie_mem hd x.prop Q.g.zero_mem)

theorem sourceWeyl_range :
    (sourceWeyl hd h).range = (weyl h).fixedInside ((Isometry.positive P).preHowe W) := by
  rw [enveloping_range]
  symm
  refine P.post_image Q hd _ _ ?_ ?_
  · intro x
    erw [sourceWeyl_gen]
    exact weyl_operator h _
  intro x
  erw [sourceWeyl_gen]
  have he : Q.postLie V x = Fock.lie 0 x.val := Schrodinger.pushSource_eq _
  erw [he]
  exact weyl_moves h rfl (lie_mem hd P.g.zero_mem x.prop)

end BMSZ.Howe
