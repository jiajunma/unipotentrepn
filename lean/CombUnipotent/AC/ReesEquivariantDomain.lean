import CombUnipotent.AC.ReesOriginComparison
import CombUnipotent.AC.OrbitWithinClosed

/-! # Retaining an equivariance condition inherited from the entire family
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

variable {E : ModuleCat.{0} A → Prop} {D H : ModuleCat.{0} R → Prop}

theorem common_inherited (he : subquotients E) (hm : E (ModuleCat.of A M))
    (hd : ∀ (X : ModuleCat.{0} A) (hx : killed σ X), E X → D (atZero σ hs X hx))
    (hc : common s t (overZero σ hs H)) :
    common s t (overZero σ hs (fun X ↦ D X ∧ H X)) := by
  have aux {U V : Submodule A M} (h : overZero σ hs H (ModuleCat.of A (layer U V))) :
      overZero σ hs (fun X ↦ D X ∧ H X) (ModuleCat.of A (layer U V)) := by
    obtain ⟨hx,a⟩ := h
    exact ⟨hx,hd _ hx (quot_member he (sub_member he hm V) _),a⟩
  exact ⟨aux hc.1,aux hc.2⟩

variable {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Algebra k R] (ι : B →ₐ[k] R)
    {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
    {Z : Set (B →ₐ[k] k)}

include hi hj hu in
theorem stable_comparison (he : subquotients E) (hm : E (ModuleCat.of A M))
    (hd : stableDomain D)
    (inheritance : ∀ (X : ModuleCat.{0} A) (hx : killed σ X), E X → D (atZero σ hs X hx))
    (cover : finiteCover ρ Z) (p q : A) (hp : ∀ x : M, s x = p • x)
    (hq : ∀ x : M, t x = q • x)
    (hk : ∀ a : A, σ a = 0 → ∃ b c : A, a = b * p + c * q)
    (hc : overZero σ hs (onSet ι Z) (ModuleCat.of A (M ⧸ (s.range ⊔ t.range)))) :
    ∃ (hx : killed σ (finalFibre s t h)) (hy : killed σ (finalFibre t s h.symm)),
      let X := atZero σ hs _ hx
      let Y := atZero σ hs _ hy
      withinSet ι D Z X ∧ withinSet ι D Z Y ∧ points ι X = points ι Y ∧
        sameClass.{w} (withinSet ι D (points ι X)) X Y := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have a := common_from_fibre σ hs s t h ι hi (kernel_of_parameters σ s t p q hp hq hk) hc
  have b := common_inherited σ hs s t he hm inheritance a
  obtain ⟨hx,hy,x,y,e⟩ := descended_classes.{w} σ hs s t h hi hj (within_stable ι hd Z).1 b
  exact ⟨hx,hy,x,y,within_support ι ρ u hu hd cover x y e⟩

end BMSZ.AC.Rees
