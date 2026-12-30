import CombUnipotent.AC.MomentCharacters
import CombUnipotent.AC.CharacterImage

/-! # The PBW variety of the transferred ideal on the full joint space -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe ClassicalSpace Analysis.SectionTen.Moment Fock
open Orbit Orbit.Levi Counting.Continuation Theory.Annihilator Symbols
open UniversalEnvelopingAlgebra Saturation.Rees
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

private theorem extend_commute {L D : Type} [LieRing L] [LieAlgebra ℂ L] [Ring D] [Algebra ℂ D]
    (μ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] D) (x : D)
    (generators : ∀ y : L, Commute (μ (ι ℂ y)) x)
    (u : UniversalEnvelopingAlgebra ℂ L) : Commute (μ u) x := by
  have h : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ : L →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ L)) := by
    rw [AV.enveloping_generated]
    trivial
  induction h using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨y,rfl⟩ := hu
    exact generators y
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact Algebra.commutes c x
  | add u v _ _ hu hv => rw [map_add]; exact hu.add_left hv
  | mul u v _ _ hu hv => rw [map_mul]; exact hu.mul_left hv

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ) [Nontrivial X]

theorem actions_commute (u : algebra P) (v : algebra Q) :
    Commute (targetIn hd h u) (sourceIn hd h v) := by
  refine extend_commute (targetIn hd h) _ (fun z ↦ ?_) u
  apply Commute.symm
  refine extend_commute (sourceIn hd h) _ (fun y ↦ ?_) v
  apply Commute.symm
  apply Subtype.ext
  change targetWeyl hd h (ι ℂ z) * sourceWeyl hd h (ι ℂ y) =
    sourceWeyl hd h (ι ℂ y) * targetWeyl hd h (ι ℂ z)
  rw [targetWeyl_gen,sourceWeyl_gen]
  exact (h.commute rfl (lie_mem hd z.prop Q.g.zero_mem) (lie_commute z.val y.val)).eq

variable (J : TwoSidedIdeal (algebra Q))

abbrev transferred : TwoSidedIdeal (algebra P) :=
  transfer (sourceIn hd h) J (targetIn hd h) (actions_commute hd h)

theorem reverse_one : reverseSource hd h 1 = 1 := by
  change sourceIn hd h (antipode _ _) = _
  rw [antipode_one,map_one]

theorem reverse_product (x y : algebra Q) :
    reverseSource hd h (x*y) = reverseSource hd h y * reverseSource hd h x := by
  change sourceIn hd h (antipode _ _) = _
  rw [antipode_mul,map_mul]
  rfl

variable (hJ : ∀ (g : Q.isometryGroup) (u : algebra Q), u ∈ J → Isometry.twist g u ∈ J)

include hJ in
/-- Formula (IT4). No reducedness, rank or nonzero quotient hypothesis is needed. -/
theorem moment_bound :
    (AV.enveloping (matrixLie P)).variety (transferred hd h J) ⊆
      AV.closure (halfLeft P Q '' {f | halfRight P Q f ∈
        (AV.enveloping (matrixLie Q)).variety J}) := by
  let a := (weyl h).restrict
  let H := incoming (sourceIn hd h) J
  let K := symbolIdeal (weylPieces a) (weyl_mono a) H (weyl_comm a)
  let _ := commutativeReduction (weylPieces a) (weyl_mono a) (weyl_comm a)
  let _ : Algebra.FiniteType ℂ (weylFibre a) := weyl_finite a
  refine character_variety K (leftSymbols hd h) (rightSymbols hd h) (halfLeft P Q)
    (halfRight P Q) ((AV.enveloping (matrixLie Q)).variety J)
    (AV.enveloping (matrixLie P)) (transferred hd h J) (fun χ _ ↦ moment_characters hd h χ) ?_ ?_
  · exact source_point (AV.enveloping (matrixLie Q)) J (weylPieces a) (weyl_mono a)
      (weyl_comm a) (reverseSource hd h) (source_order hd h) (reverse_one hd h)
      (.inr (reverse_product hd h)) H (fun _ hu ↦ incoming_mem (sourceIn hd h) J hu)
  refine target_point (AV.enveloping (matrixLie P)) (transferred hd h J)
    (weylPieces a) (weyl_mono a) (weyl_comm a) (targetIn hd h).toLinearMap
    (target_order hd h) (map_one (targetIn hd h)) (.inl (map_mul (targetIn hd h))) H
    (fun u ↦ (mem_transfer _ _ _ (actions_commute hd h) u).mpr) ?_
  intro i u hu y hy e
  obtain ⟨v,_,hv,ev⟩ := incoming_kernel hd h J hJ i u hu hy e
  exact ⟨v,hv,ev⟩

end BMSZ.AC.IdealTransfer
