import CombUnipotent.AC.ReesRationalParts
import CombUnipotent.AC.ReesRestrictionZero
import CombUnipotent.AC.OrbitStableDomain

/-! # The rational domain of the compact cover and its inheritance at the origin
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

open Orbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {R : Type} [Ring R] [Algebra ℂ R] (u : G → Rˣ)

def rationalDomain (X : ModuleCat.{0} R) : Prop :=
  Rational s (linearMove u ℂ X)

theorem rational_stable : stableDomain (rationalDomain s u) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro X Y e hx
    exact rational_image hx (forgetMap (algebraMap ℂ R) e.toLinearMap)
      e.surjective (linear_move_map u e.toLinearMap)
  · intro X hx U
    exact ⟨rational_sub hx (forgetMap (algebraMap ℂ R)
        (X := ModuleCat.of R U) U.subtype) U.subtype_injective (linear_move_map u _),
      rational_image hx (forgetMap (algebraMap ℂ R) (Y := ModuleCat.of R (X ⧸ U)) U.mkQ)
        U.mkQ_surjective (linear_move_map u _)⟩
  · intro X Y hx hy
    exact rational_sum hx hy (linearMove u ℂ (ModuleCat.of R (X × Y))) (fun _ _ _ ↦ rfl)
  · intro X h
    have : Subsingleton (underlying (algebraMap ℂ R) X) := h
    exact rational_trivial

theorem rational_at_zero {A : Type} [Ring A] [Algebra ℂ A]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ) (v : G → Aˣ)
    (hu : ∀ g, σ (v g) = (u g : R)) (X : ModuleCat.{0} A) (hx : killed σ.toRingHom X)
    (hr : rationalDomain s v X) : rationalDomain s u (atZero σ.toRingHom hs X hx) :=
  rational_image hr (identityAtZero σ hs hx) (identity_onto σ hs hx)
    (identity_intertwines σ hs hx v u hu)

end BMSZ.AC.Rees
