import CombUnipotent.AC.ReesRationalDomain
import CombUnipotent.AC.ReesEquivariantDomain

/-! # Comparison in the rational category of the full compact cover
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

universe w

open Orbit
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ)
    (v : G → Aˣ) (u : G → Rˣ) (hu : ∀ g, σ (v g) = (u g : R))
    (p q : End A M) (h : Commute p q) [IsNoetherian A M]
    (hi : Function.Injective p) (hj : Function.Injective q)
    (hr : rationalDomain s v (ModuleCat.of A M))

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (ι : B →ₐ[ℂ] R) (ρ : G → B →ₐ[ℂ] B)
    (hc : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
    {Z : Set (B →ₐ[ℂ] ℂ)}

include hi hj hu hr hc in
theorem rational_comparison (cover : finiteCover ρ Z)
    (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)
    (hk : ∀ z : A, σ z = 0 → ∃ c d : A, z = c * a + d * b)
    (ho : overZero σ.toRingHom hs (onSet ι Z) (ModuleCat.of A (M ⧸ (p.range ⊔ q.range)))) :
    ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
      let X := atZero σ.toRingHom hs _ hx
      let Y := atZero σ.toRingHom hs _ hy
      withinSet ι (rationalDomain s u) Z X ∧ withinSet ι (rationalDomain s u) Z Y ∧
        points ι X = points ι Y ∧
        sameClass.{w} (withinSet ι (rationalDomain s u) (points ι X)) X Y :=
  stable_comparison σ.toRingHom hs p q h hi hj ι ρ u hc (rational_stable s v).1 hr
    (rational_stable s u) (rational_at_zero s u σ hs v hu) cover a b ha hb hk ho

end BMSZ.AC.Rees
