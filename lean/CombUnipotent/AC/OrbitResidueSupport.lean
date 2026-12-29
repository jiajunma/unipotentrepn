import CombUnipotent.AC.OrbitSeparateResidue
import CombUnipotent.AC.OrbitPointSet
import CombUnipotent.AC.OrbitComplement

/-! # Vanishing at the chosen point cuts out the remaining support
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R)

variable {X Y : ModuleCat.{0} R} {Z : Set (B →ₐ[k] k)}
variable {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
variable {T U : Set (B →ₐ[k] k)} {S : Finset (Set (B →ₐ[k] k))}

include hu in
theorem meets_piece (hf : finiteOver ι X) (hU : homogeneous ρ U)
    {x : B →ₐ[k] k} (hx : x ∈ U) (hp : x ∈ points ι X) :
    coordinateIdeal ι X ≤ equations U := by
  intro a ha
  rw [mem_equations]
  intro y hy
  obtain ⟨g,rfl⟩ := hU.2 _ hx y hy
  exact (mem_points ι hf _).mp (points_stable ι ρ u hu hf x hp g) ha

include hu in
theorem complement_residue (ht : cutOut T) (hs : ∀ V ∈ S, homogeneous ρ V)
    (hU : U ∈ S) {x : B →ₐ[k] k} (hx : x ∈ U) (hn : x ∉ T) :
    complement ι x (onSet ι (adjoinPieces T S)) =
      onSet ι (adjoinPieces T (residue S U)) := by
  obtain ⟨b,hb,hv⟩ := avoid_residue ρ ht hs hU hx hn
  funext M
  apply propext
  rw [complement, onSet_iff, onSet_iff]
  constructor
  · rintro ⟨⟨hf,hp⟩,ha⟩
    refine ⟨hf,fun y hy ↦ ?_⟩
    rcases hp hy with h | ⟨V,hV,hyV⟩
    · exact Or.inl h
    refine Or.inr ⟨V,Finset.mem_filter.mpr ⟨hV,?_⟩,hyV⟩
    intro hi
    have hj := meets_piece ι ρ u hu hf (hs _ hV) hyV hy
    exact (mem_points ι hf x).mpr (hj.trans (hi.trans (eqs_at hx))) ha
  rintro ⟨hf,hp⟩
  refine ⟨⟨hf,fun y hy ↦ ?_⟩,?_⟩
  · rcases hp hy with h | ⟨V,hV,hyV⟩
    · exact Or.inl h
    exact Or.inr ⟨V,(Finset.mem_filter.mp hV).1,hyV⟩
  by_contra h
  exact hb (hv _ (hp h))

end BMSZ.AC.Orbit
