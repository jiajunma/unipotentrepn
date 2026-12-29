import CombUnipotent.AC.OrbitStableRemoval

/-! # Closed injectivity on every stable domain of equivariant modules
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
theorem within_pieces (hd : stableDomain D) (ht : cutOut T)
    (hf : ∀ V ∈ F, homogeneous ρ V)
    (hX : withinSet ι D T X) (hY : withinSet ι D T Y)
    (eq : sameClass.{w} (withinSet ι D (adjoinPieces T F)) X Y) :
    sameClass.{w} (withinSet ι D T) X Y := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hn : ∃ U ∈ F, ¬ U ⊆ T
    · obtain ⟨U,hU,e⟩ := remove_within ι ρ u hu hd ht hf hn hX hY eq
      exact ih _ (residue_ssubset hU) (fun _ hv ↦ hf _ (Finset.mem_filter.mp hv).1) e
    have ha : adjoinPieces T F = T := by
      refine Set.Subset.antisymm ?_ (fun _ h ↦ Or.inl h)
      rintro y (hy | ⟨V,hV,hy⟩)
      · exact hy
      exact (show V ⊆ T from not_not.mp fun h ↦ hn ⟨V,hV,h⟩) hy
    rwa [ha] at eq

include hu in
theorem within_closed (hd : stableDomain D) (hc : finiteCover ρ Z)
    (ht : cutOut T) (hi : T ⊆ Z)
    (hX : withinSet ι D T X) (hY : withinSet ι D T Y)
    (eq : sameClass.{w} (withinSet ι D Z) X Y) :
    sameClass.{w} (withinSet ι D T) X Y := by
  obtain ⟨F,hf,rfl⟩ := finiteCover.adjoin ρ hc hi
  exact within_pieces ι ρ u hu hd ht hf hX hY eq

include hu in
theorem within_support (hd : stableDomain D) (hc : finiteCover ρ Z)
    (hX : withinSet ι D Z X) (hY : withinSet ι D Z Y)
    (eq : sameClass.{w} (withinSet ι D Z) X Y) :
    points ι X = points ι Y ∧ sameClass.{w} (withinSet ι D (points ι X)) X Y := by
  have e := same_support ι ρ u hu hc hX.2 hY.2 (eq.mono (fun _ a ↦ a.2))
  exact ⟨e,within_closed ι ρ u hu hd hc (cutOut_points ι hX.2.1)
    ((onSet_iff ι).mp hX.2).2 ⟨hX.1,(onSet_iff ι).mpr ⟨hX.2.1,Set.Subset.rfl⟩⟩
    ⟨hY.1,(onSet_iff ι).mpr ⟨hY.2.1,e.ge⟩⟩ eq⟩

end BMSZ.AC.Orbit
