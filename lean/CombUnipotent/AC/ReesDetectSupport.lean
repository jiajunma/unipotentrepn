import CombUnipotent.AC.ReesDescended
import CombUnipotent.AC.OrbitDetectSupport

/-! # Support and class on the actual support after both specializations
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
theorem detect_support (cover : finiteCover ρ Z)
    (hc : common s t (overZero σ hs (onSet ι Z))) :
    ∃ (hx : killed σ (finalFibre s t h)) (hy : killed σ (finalFibre t s h.symm)),
      let X := atZero σ hs _ hx
      let Y := atZero σ hs _ hy
      onSet ι Z X ∧ onSet ι Z Y ∧ points ι X = points ι Y ∧
        sameClass.{w} (onSet ι (points ι X)) X Y := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨hx,hy,a,b,e⟩ := descended_classes.{w} σ hs s t h hi hj (onSet_parts ι Z) hc
  have eq := same_support ι ρ u hu cover a b e
  refine ⟨hx,hy,a,b,eq,?_⟩
  refine closed_injective ι ρ u hu cover (cutOut_points ι a.1)
    ((onSet_iff ι).mp a).2 ((onSet_iff ι).mpr ⟨a.1,Set.Subset.rfl⟩)
    ((onSet_iff ι).mpr ⟨b.1,?_⟩) e
  exact eq.ge

end BMSZ.AC.Rees
