import CombUnipotent.Howe.WeylNatural

/-!
# The common operator is fixed under both full groups

Rotate inside the generated algebra. Equality of the two ambient
operators then yields constancy along both adjoint orbits.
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
variable [Nontrivial X]

theorem rotate_pair (a : P.isometryGroup) (b : Q.isometryGroup) :
    ∃ f : (weyl h).algebra →ₐ[ℂ] (weyl h).algebra,
      ∀ x, f ((weyl h).element x) = (weyl h).element (howeAction (a.val,b.val) x) := by
  let R := (howeAction (a.val,b.val)).toLinearMap
  have r : ∀ x y, (P.howeSpace Q hd).B (R x) (R y) = (P.howeSpace Q hd).B x y :=
    P.homB_howeAction Q a.prop b.prop
  exact ⟨_,(weyl h).restrict.rotate_gen R r (P.howeSpace Q hd).nondegenerate
    (weyl h).restrict_full⟩

theorem joint_constancy (u : UniversalEnvelopingAlgebra ℂ (matrixLie P))
    (v : UniversalEnvelopingAlgebra ℂ (matrixLie Q))
    (e : targetWeyl hd h u = sourceWeyl hd h v) :
    (∀ a : P.isometryGroup, targetWeyl hd h (twist a u) = targetWeyl hd h u) ∧
    (∀ b : Q.isometryGroup, sourceWeyl hd h (twist b v) = sourceWeyl hd h v) := by
  have eq : targetIn hd h u = sourceIn hd h v := Subtype.ext e
  have pair (a : P.isometryGroup) (b : Q.isometryGroup) :
      targetIn hd h (twist a u) = sourceIn hd h (twist b v) := by
    obtain ⟨f,hf⟩ := rotate_pair hd h a b
    rw [← targetIn_natural hd h a b f hf,eq,sourceIn_natural hd h a b f hf]
  constructor
  · intro a
    have he := pair a 1
    rw [twist_one,← eq] at he
    exact congrArg Subtype.val he
  intro b
  have he := pair 1 b
  rw [twist_one,eq] at he
  exact congrArg Subtype.val he.symm

end BMSZ.Howe
