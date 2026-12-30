import CombUnipotent.AC.PairedOperators

/-! # Lifting each invariant quadratic by a single target Lie letter -/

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

theorem target_quadratic :
    invariant ((Isometry.positive Q).postHowe V) 2 ≤
      (targetLetters hd h).map ((weyl h).restrict.symbol 2) := by
  intro p hp
  obtain ⟨T,ht,he,hs⟩ := quadratic_map (P.howeSpace Q hd) (P.post_positive_preserves Q) hp
  obtain ⟨Y,hY⟩ := P.full_skew_pre Q hd ht hs
  have e : P.preLie W (-Y) = T := by
    apply LinearMap.ext
    intro f
    rw [hY]
    ext x
    change -(f (-(Y.val x))) = _
    rw [map_neg,neg_neg]
    rfl
  let y : matrixLie P := -Y
  have hpre : Fock.lie y.val 0 = T := (Schrodinger.pushTarget_eq _).symm.trans e
  have hm := target_moves hd h y
  rw [hpre] at hm
  have hy : targetIn hd h (ι ℂ y) ∈ targetLetters hd h :=
    ⟨ι ℂ y,((AV.enveloping (matrixLie P)).gen y).prop,rfl⟩
  refine ⟨(-2 : ℂ) • targetIn hd h (ι ℂ y),Submodule.smul_mem _ _ hy,?_⟩
  rw [map_smul]
  funext z
  exact ((weyl h).restrict.quadratic_symbol (P.howeSpace Q hd).nondegenerate
    ((weyl h).restrict_full.ge trivial) hm z).trans (he z).symm

theorem rotations_preserve :
    ∀ g ∈ rotations V Q, ∀ x y, P.homB Q (g x) (g y) = P.homB Q x y := by
  rintro _ ⟨g,rfl⟩
  exact post_form P g

include hd h in
theorem rotation_quadratics : QuadraticInvariants (rotations V Q) :=
  full_quadratics (weyl h).restrict (targetLetters hd h) (P.howeSpace Q hd).nondegenerate
    (weyl h).restrict_full (rotations_preserve (P := P)) compact_le
    (P.post_positive_invariants Q hd) (target_degree hd h) (target_fixed hd h)
    (target_quadratic hd h)

end BMSZ.AC.IdealTransfer
