import CombUnipotent.AC.OrbitFiniteCover

/-! # Restricting a finite orbit cover to a stable subset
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

theorem finiteCover.restrict (hc : finiteCover ρ Z) (ht : T ⊆ Z)
    (hs : ∀ x ∈ T, ∀ g, x.comp (ρ g) ∈ T) : finiteCover ρ T := by
  obtain ⟨S,hS,h⟩ := hc
  refine ⟨S.filter (· ⊆ T),fun U hU ↦ hS _ (Finset.mem_filter.mp hU).1,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨U,hU,hy⟩ := (h x).mp (ht hx)
    refine ⟨U,Finset.mem_filter.mpr ⟨hU,?_⟩,hy⟩
    intro y hy'
    obtain ⟨g,rfl⟩ := (hS _ hU).2 x hy y hy'
    exact hs _ hx g
  rintro ⟨U,hU,hy⟩
  exact (Finset.mem_filter.mp hU).2 hy

include hu in
theorem finiteCover.supports (hc : finiteCover ρ Z) (hX : onSet ι Z X) (hY : onSet ι Z Y) :
    finiteCover ρ (points ι X ∪ points ι Y) := by
  apply finiteCover.restrict ρ hc (Set.union_subset ((onSet_iff ι).mp hX).2 ((onSet_iff ι).mp hY).2)
  rintro x (hx|hy) g
  · exact Or.inl (points_stable ι ρ u hu hX.1 x hx g)
  · exact Or.inr (points_stable ι ρ u hu hY.1 x hy g)

end BMSZ.AC.Orbit
