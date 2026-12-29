import CombUnipotent.AC.OrbitClassAt
import CombUnipotent.AC.OrbitResidueSupport

/-! # Selecting and testing a maximal orbit outside a closed target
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
theorem select_point (ht : cutOut T) (hs : ∀ V ∈ S, homogeneous ρ V)
    (hn : ∃ U ∈ S, ¬ U ⊆ T)
    (hX : onSet ι (adjoinPieces T S) X) (hY : onSet ι (adjoinPieces T S) Y)
    (eq : sameClass.{w} (onSet ι (adjoinPieces T S)) X Y) :
    ∃ U ∈ S, ∃ x ∈ U, x ∉ T ∧ (x ∈ points ι X ↔ x ∈ points ι Y) ∧
      (x ∉ points ι X → sameClass.{w} (onSet ι (adjoinPieces T (residue S U))) X Y) := by
  obtain ⟨U,hU,hnU,hm⟩ := minimal_equations S T hn
  obtain ⟨x,hx,hnx⟩ := Set.not_subset.mp hnU
  obtain ⟨b,hb,hz⟩ := avoid_residue ρ ht hs hU hx hnx
  obtain ⟨h,d⟩ := class_at_point ι ρ u hu _ (residue_bound hm) x (Or.inl hx) b hb
    (fun y hy h ↦ (hs _ hU).2 x hx y (hy.resolve_right (fun h' ↦ h (hz y h')))) hX hY eq
  refine ⟨U,hU,x,hx,hnx,h,?_⟩
  rwa [complement_residue ι ρ u hu ht hs hU hx hnx] at d

end BMSZ.AC.Orbit
