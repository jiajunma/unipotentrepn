import CombUnipotent.AC.ReesCommonFromFibre
import CombUnipotent.AC.ReesDetectSupport

/-! # Comparing both actual fibres from a bound on the unsaturated origin alone
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

universe w

open Orbit

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M]
    (σ : A →+* R) (hs : Function.Surjective σ)
    (s t : End A M) (h : Commute s t) [IsNoetherian A M]
    (hi : Function.Injective s) (hj : Function.Injective t)

variable {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Algebra k R] (ι : B →ₐ[k] R)
    {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
    {Z : Set (B →ₐ[k] k)}

include hi hj hu in
theorem origin_comparison (cover : finiteCover ρ Z)
    (p q : A) (hp : ∀ x : M, s x = p • x) (hq : ∀ x : M, t x = q • x)
    (hk : ∀ a : A, σ a = 0 → ∃ b c : A, a = b * p + c * q)
    (hc : overZero σ hs (onSet ι Z) (ModuleCat.of A (M ⧸ (s.range ⊔ t.range)))) :
    ∃ (hx : killed σ (finalFibre s t h)) (hy : killed σ (finalFibre t s h.symm)),
      let X := atZero σ hs _ hx
      let Y := atZero σ hs _ hy
      onSet ι Z X ∧ onSet ι Z Y ∧ points ι X = points ι Y ∧
        sameClass.{w} (onSet ι (points ι X)) X Y := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  exact detect_support σ hs s t h hi hj ι ρ u hu cover
    (common_from_fibre σ hs s t h ι hi (kernel_of_parameters σ s t p q hp hq hk) hc)

end BMSZ.AC.Rees
