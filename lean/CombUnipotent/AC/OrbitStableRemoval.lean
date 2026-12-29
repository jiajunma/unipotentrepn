import CombUnipotent.AC.OrbitStableDomain

/-! # Removing an orbit while retaining the prescribed equivariance condition
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

universe w

variable {R : Type} [Ring R] {D S : ModuleCat.{0} R → Prop}
    {X Y : ModuleCat.{0} R}

variable {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Algebra k R] (ι : B →ₐ[k] R)
    {Γ : Type} (ρ : Γ → B →ₐ[k] B) (u : Γ → Rˣ)
    (hu : ∀ g a, ι (ρ g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
    {T U Z : Set (B →ₐ[k] k)} {F : Finset (Set (B →ₐ[k] k))}

include hu in
theorem within_residue (ht : cutOut T) (hf : ∀ V ∈ F, homogeneous ρ V)
    (hU : U ∈ F) {x : B →ₐ[k] k} (hx : x ∈ U) (hn : x ∉ T) :
    complement ι x (withinSet ι D (adjoinPieces T F)) =
      withinSet ι D (adjoinPieces T (residue F U)) := by
  funext M
  change ((D M ∧ onSet ι (adjoinPieces T F) M) ∧ vanishes (denominators ι x) M) =
    (D M ∧ onSet ι (adjoinPieces T (residue F U)) M)
  rw [← complement_residue ι ρ u hu ht hf hU hx hn]
  exact propext and_assoc

include hu in
theorem remove_within (hd : stableDomain D) (ht : cutOut T)
    (hf : ∀ V ∈ F, homogeneous ρ V)
    (hn : ∃ U ∈ F, ¬ U ⊆ T) (hX : withinSet ι D T X) (hY : withinSet ι D T Y)
    (eq : sameClass.{w} (withinSet ι D (adjoinPieces T F)) X Y) :
    ∃ U ∈ F, sameClass.{w} (withinSet ι D (adjoinPieces T (residue F U))) X Y := by
  obtain ⟨U,hU,hnU,hm⟩ := minimal_equations F T hn
  obtain ⟨x,hx,hnx⟩ := Set.not_subset.mp hnU
  obtain ⟨b,hb,hz⟩ := avoid_residue ρ ht hf hU hx hnx
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hs := within_stable ι hd (adjoinPieces T F)
  have fin : ∀ M, withinSet ι D (adjoinPieces T F) M → finiteOver ι M :=
    fun _ h ↦ h.2.1
  obtain ⟨_,_,_,hl⟩ := generic_length ι ρ u hu hs.1 fin _ x (Or.inl hx)
    (fun _ h ↦ (residue_bound hm).trans (radical_bound ι h.2)) b hb
    (fun y hy h ↦ (hf _ hU).2 x hx y (hy.resolve_right (fun h' ↦ h (hz y h'))))
  have hi : T ⊆ adjoinPieces T F := fun _ h ↦ Or.inl h
  refine ⟨U,hU,?_⟩
  rw [← within_residue ι ρ u hu ht hf hU hx hnx]
  exact remove_point_orbit ι x hs.1 fin hs.2.1 hs.2.2 hl
    ⟨⟨hX.1,onSet_mono ι hi hX.2⟩,hX.2.2 x hnx⟩
    ⟨⟨hY.1,onSet_mono ι hi hY.2⟩,hY.2.2 x hnx⟩ eq

end BMSZ.AC.Orbit
