import CombUnipotent.Howe.WeylSchwartz
import CombUnipotent.Howe.CenterEmbedding

/-!
# One intertwiner for both operator algebras

The normalized isomorphism between the two Weyl images
simultaneously intertwines both enveloping actions. Restriction
and a single linear extension preserve the joint test.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment Fock
open BMSZ.AC BMSZ.Howe.CenterTransfer Theory.GoodOscillator
open UniversalEnvelopingAlgebra
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {V W X Y : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup X] [Module ℂ X] [Nontrivial X]
  [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X} {σ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ Y}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ)
  (k : Quantization.CCR (P.howeSpace Q hd) σ)

theorem compare_target :
    (compareWeyl h k).toAlgHom.comp (targetIn hd h) = targetIn hd k := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change compareWeyl h k (targetIn hd h (ι ℂ x)) = targetIn hd k (ι ℂ x)
  rw [targetIn_gen,targetIn_gen,compare_operator]

theorem compare_source :
    (compareWeyl h k).toAlgHom.comp (sourceIn hd h) = sourceIn hd k := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change compareWeyl h k (sourceIn hd h (ι ℂ x)) = sourceIn hd k (ι ℂ x)
  rw [sourceIn_gen,sourceIn_gen,compare_operator]

variable {S A : ClassicalGroup}
  {B B' : Type} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
  {D : Directions S.G B} {D' : Directions A.G B'}
  {v : Realization S D} {v' : Realization A D'}
  {Z Z' : Type} {C : Center S.sig Z B} {C' : Center A.sig Z' B'}
  {H : v.HarishChandra C} {H' : v'.HarishChandra C'}
  (a : B →ₐ[ℂ] AC.Symbols.algebra P) (a' : B' →ₐ[ℂ] AC.Symbols.algebra Q)

theorem change_tests (t : Tests H H' ((targetWeyl hd h).comp a) ((sourceWeyl hd h).comp a')) :
    Tests H H' ((targetWeyl hd k).comp a) ((sourceWeyl hd k).comp a') := by
  have j : Tests H H' ((targetIn hd h).comp a) ((sourceIn hd h).comp a') :=
    Tests.pull (weyl h).algebra.val t
  have g := j.push (compareWeyl h k).toAlgHom (compareWeyl h k).injective
  rw [← AlgHom.comp_assoc,← AlgHom.comp_assoc,compare_target,compare_source] at g
  exact g.push (weyl k).algebra.val Subtype.val_injective

end BMSZ.Howe.JointTest
