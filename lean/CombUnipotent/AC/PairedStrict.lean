import CombUnipotent.AC.PairedQuadratics

/-! # Strict filtered lifting for actual Howe dual pairs -/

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

variable {T : Type} [AddCommGroup T] [Module ℂ T]
  (p : (weyl h).algebra →ₗ[ℂ] T)

/-- This includes the identity on the Weyl algebra and all equivariant
quotients, without a nonzero assumption on the quotient. -/
theorem weyl_strict (i : ℕ) :
    let R := ((pbw P).V^i).map (p.comp (targetIn hd h).toLinearMap)
    invariantPiece (weyl h).restrict (rotations V Q) p (2*i) = (R : Set T) ∧
    invariantPiece (weyl h).restrict (rotations V Q) p (2*i+1) = (R : Set T) :=
  paired_lift (weyl h).restrict p (targetIn hd h) (pbw P).V
    (P.howeSpace Q hd).nondegenerate (weyl h).restrict_full (rotations_preserve (P := P))
    (rotation_quadratics hd h) (target_unit hd h) (target_degree hd h) (target_fixed hd h)
    ((restrict_invariant compact_le _).trans (target_quadratic hd h))
    (average_lift (weyl h).restrict hd (weyl h).restrict_full p) i

theorem weyl_kernel (hs : StableKernel (weyl h).restrict (rotations V Q) p)
    (i : ℕ) (u : algebra P) (hu : u ∈ (pbw P).V^(i+1))
    {y : (weyl h).algebra} (hy : y ∈ (weyl h).restrict.piece (2*i+1))
    (e : p y = p (targetIn hd h u)) :
    ∃ v ∈ (pbw P).V^(i+1), p (targetIn hd h v) = 0 ∧ u-v ∈ (pbw P).V^i :=
  leading_kernel (weyl h).restrict p (targetIn hd h) (pbw P).V
    (P.howeSpace Q hd).nondegenerate (weyl h).restrict_full (rotations_preserve (P := P))
    (rotation_quadratics hd h) (target_unit hd h) (target_degree hd h) (target_fixed hd h)
    ((restrict_invariant compact_le _).trans (target_quadratic hd h))
    (average_lift (weyl h).restrict hd (weyl h).restrict_full p)
    hs (pbw P).unit i u hu hy e

end BMSZ.AC.IdealTransfer
