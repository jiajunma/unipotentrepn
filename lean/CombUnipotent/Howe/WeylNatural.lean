import CombUnipotent.Howe.WeylCodomain

/-!
# Conjugation of both enveloping actions at once

A pair of full isometries implements the corresponding pair of
adjoint actions on all quadratic generators. This covers the
determinant minus one component as well.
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

open AC.Isometry

variable [Nontrivial X] (a : P.isometryGroup) (b : Q.isometryGroup)
    (f : (weyl h).algebra →ₐ[ℂ] (weyl h).algebra)
    (hf : ∀ x, f ((weyl h).element x) = (weyl h).element (howeAction (a.val,b.val) x))

include hf

theorem targetIn_natural (u : UniversalEnvelopingAlgebra ℂ (matrixLie P)) :
    f (targetIn hd h u) = targetIn hd h (twist a u) := by
  suffices e : f.comp (targetIn hd h) = (targetIn hd h).comp (action a) from
    DFunLike.congr_fun e u
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change f (targetIn hd h (ι ℂ x)) = targetIn hd h (action a (ι ℂ x))
  rw [action_gen,targetIn_gen,targetIn_gen]
  refine map_operatorIn h h f (howeAction (a.val,b.val))
    (P.homB_howeAction Q a.prop b.prop) hf _ _ ?_
  intro v
  ext y
  simp only [Fock.lie_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.zero_apply,
    zero_sub,howeAction_apply,map_neg]
  change -(b.val (v (a.val.symm (a.val (x.val (a.val.symm y)))))) = _
  rw [a.val.symm_apply_apply]

theorem sourceIn_natural (u : UniversalEnvelopingAlgebra ℂ (matrixLie Q)) :
    f (sourceIn hd h u) = sourceIn hd h (twist b u) := by
  suffices e : f.comp (sourceIn hd h) = (sourceIn hd h).comp (action b) from
    DFunLike.congr_fun e u
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change f (sourceIn hd h (ι ℂ x)) = sourceIn hd h (action b (ι ℂ x))
  rw [action_gen,sourceIn_gen,sourceIn_gen]
  refine map_operatorIn h h f (howeAction (a.val,b.val))
    (P.homB_howeAction Q a.prop b.prop) hf _ _ ?_
  intro v
  ext y
  simp only [Fock.lie_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.zero_apply,
    sub_zero,howeAction_apply,map_zero]
  change b.val (x.val (b.val.symm (b.val (v (a.val.symm y))))) = _
  rw [b.val.symm_apply_apply]

end BMSZ.Howe
