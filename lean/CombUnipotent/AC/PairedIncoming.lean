import CombUnipotent.AC.PairedStrict
import CombUnipotent.AC.TransferStability

/-! # The ordinary associated graded of the incoming right quotient -/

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

variable (J : TwoSidedIdeal (algebra Q))

/-- Linear projection. The right ideal need not be two-sided. -/
abbrev rightProjection := ((incoming (sourceIn hd h) J).restrictScalars ℂ).mkQ

theorem projection_zero (x : (weyl h).algebra) :
    rightProjection hd h J x = 0 ↔ x ∈ incoming (sourceIn hd h) J :=
  Submodule.Quotient.mk_eq_zero _

variable (hJ : ∀ (g : Q.isometryGroup) (u : algebra Q), u ∈ J → Isometry.twist g u ∈ J)

include hJ in
theorem right_stable :
    StableKernel (weyl h).restrict (rotations V Q) (rightProjection hd h J) := by
  rintro _ ⟨g,rfl⟩ f hf x hx
  rw [projection_zero] at hx ⊢
  exact map_incoming (sourceIn hd h) J J (Isometry.twist g).toAlgHom
    (fun z ↦ ⟨_,Isometry.twist_gen g z⟩) (hJ g) f (sourceIn_natural hd h 1 g f hf) hx

include hJ in
theorem incoming_kernel (i : ℕ) (u : algebra P) (hu : u ∈ (pbw P).V^(i+1))
    {y : (weyl h).algebra} (hy : y ∈ (weyl h).restrict.piece (2*i+1))
    (e : targetIn hd h u - y ∈ incoming (sourceIn hd h) J) :
    ∃ v ∈ (pbw P).V^(i+1), targetIn hd h v ∈ incoming (sourceIn hd h) J ∧
      u-v ∈ (pbw P).V^i := by
  rw [← projection_zero,map_sub,sub_eq_zero] at e
  obtain ⟨v,hv,ev,hv'⟩ := weyl_kernel hd h _ (right_stable hd h J hJ) i u hu hy e.symm
  exact ⟨v,hv,(projection_zero hd h J _).mp ev,hv'⟩

end BMSZ.AC.IdealTransfer
