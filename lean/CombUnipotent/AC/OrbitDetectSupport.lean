import CombUnipotent.AC.OrbitCoverRestrict
import CombUnipotent.AC.OrbitClosedPoints

/-! # An equivariant class on a finite union of orbits detects the full support
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

universe w

variable {k B R : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

variable {X Y : ModuleCat.{0} R} {Z : Set (B →ₐ[k] k)}
variable {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
variable {T U : Set (B →ₐ[k] k)} {S : Finset (Set (B →ₐ[k] k))}

include hu in
theorem support_le (hc : finiteCover ρ Z)
    (hX : onSet ι Z X) (hY : onSet ι Z Y) (eq : sameClass.{w} (onSet ι Z) X Y) :
    points ι X ⊆ points ι Y := by
  have hi : points ι X ∪ points ι Y ⊆ Z :=
    Set.union_subset ((onSet_iff ι).mp hX).2 ((onSet_iff ι).mp hY).2
  have hx : onSet ι (points ι X ∪ points ι Y) X :=
    (onSet_iff ι).mpr ⟨hX.1,Set.subset_union_left⟩
  have hy : onSet ι (points ι X ∪ points ι Y) Y :=
    (onSet_iff ι).mpr ⟨hY.1,Set.subset_union_right⟩
  have ht := cutOut_points ι hY.1
  have he := closed_injective ι ρ u hu hc (cutOut_union (cutOut_points ι hX.1) ht)
    hi hx hy eq
  obtain ⟨S,hs,hS⟩ := finiteCover.adjoin ρ (finiteCover.supports ι ρ u hu hc hX hY)
    Set.subset_union_right
  rw [hS] at hx hy he
  intro z hz
  by_contra hn
  have hz' : z ∈ adjoinPieces (points ι Y) S := hS ▸ (show z ∈ points ι X ∪ points ι Y from Or.inl hz)
  obtain ⟨V,hV,hv⟩ := hz'.resolve_left hn
  obtain ⟨U,hU,x,hxu,hnx,hxy,_⟩ := select_point ι ρ u hu ht hs
    ⟨V,hV,fun h ↦ hn (h hv)⟩ hx hy he
  have h : x ∈ points ι X ∪ points ι Y := by
    rw [hS]
    exact Or.inr ⟨U,hU,hxu⟩
  exact hnx (hxy.mp (h.resolve_right hnx))

include hu in
theorem same_support (hc : finiteCover ρ Z)
    (hX : onSet ι Z X) (hY : onSet ι Z Y) (eq : sameClass.{w} (onSet ι Z) X Y) :
    points ι X = points ι Y :=
  Set.Subset.antisymm (support_le ι ρ u hu hc hX hY eq)
    (support_le ι ρ u hu hc hY hX (fun A _ v h ↦ (eq A v h).symm))

end BMSZ.AC.Orbit
