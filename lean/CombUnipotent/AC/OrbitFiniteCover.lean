import CombUnipotent.AC.OrbitClosedInjection

/-! # Class equality on a finite union descends to any closed bound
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

/-- A finite union of sets on which the indicated transformations are
transitive. No choice of a connected component of the group is made. -/
def finiteCover (Z : Set (B →ₐ[k] k)) : Prop :=
  ∃ S : Finset (Set (B →ₐ[k] k)), (∀ V ∈ S, homogeneous ρ V) ∧
    ∀ x, x ∈ Z ↔ ∃ V ∈ S, x ∈ V

theorem finiteCover.adjoin (hc : finiteCover ρ Z) (ht : T ⊆ Z) :
    ∃ S : Finset (Set (B →ₐ[k] k)), (∀ V ∈ S, homogeneous ρ V) ∧
      Z = adjoinPieces T S := by
  obtain ⟨S,hs,h⟩ := hc
  refine ⟨S,hs,Set.ext fun x ↦ ⟨fun hx ↦ Or.inr ((h x).mp hx),?_⟩⟩
  exact fun hx ↦ hx.elim (fun hy ↦ ht hy) (h x).mpr

include hu in
theorem closed_injective (hc : finiteCover ρ Z) (ht : cutOut T) (hi : T ⊆ Z)
    (hX : onSet ι T X) (hY : onSet ι T Y)
    (eq : sameClass.{w} (onSet ι Z) X Y) : sameClass.{w} (onSet ι T) X Y := by
  obtain ⟨S,hs,rfl⟩ := finiteCover.adjoin ρ hc hi
  exact closed_pieces ι ρ u hu ht hs hX hY eq

end BMSZ.AC.Orbit
