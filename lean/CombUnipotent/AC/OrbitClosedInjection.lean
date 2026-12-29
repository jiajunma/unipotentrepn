import CombUnipotent.AC.OrbitSelection
import Mathlib.Data.Finset.Card

/-! # Closed support injectivity by finite orbit descent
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

theorem onSet_mono {V : Set (B →ₐ[k] k)} (hs : Z ⊆ V) (h : onSet ι Z X) : onSet ι V X :=
  ⟨h.1,fun x hn ↦ h.2 x (mt (@hs x) hn)⟩

include hu in
theorem closed_pieces (ht : cutOut T) (hs : ∀ V ∈ S, homogeneous ρ V)
    (hX : onSet ι T X) (hY : onSet ι T Y)
    (eq : sameClass.{w} (onSet ι (adjoinPieces T S)) X Y) :
    sameClass.{w} (onSet ι T) X Y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : ∃ U ∈ S, ¬ U ⊆ T
    · have hi : T ⊆ adjoinPieces T S := fun _ h ↦ Or.inl h
      obtain ⟨U,hU,x,_,hxt,_,h⟩ := select_point ι ρ u hu ht hs hn
        (onSet_mono ι hi hX) (onSet_mono ι hi hY) eq
      exact ih _ (residue_ssubset hU) (fun _ hv ↦ hs _ (Finset.mem_filter.mp hv).1)
        (h fun hp ↦ hp (hX.2 x hxt))
    have ha : adjoinPieces T S = T := by
      refine Set.Subset.antisymm ?_ (fun _ h ↦ Or.inl h)
      rintro y (hy | ⟨U,hU,hy⟩)
      · exact hy
      exact (show U ⊆ T from not_not.mp fun h ↦ hn ⟨U,hU,h⟩) hy
    rwa [ha] at eq

end BMSZ.AC.Orbit
