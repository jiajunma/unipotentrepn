import CombUnipotent.Orbit.Eigenflag.GraphComponents

/-! # Formal graphs of a finite projection with common local coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {I : Ideal A}
  {ι : Type*} {x : ι → A →ₐ[k] k}

variable {B : Type} [CommRing B] [Algebra k B]


variable {σ : Type*} [Finite σ]

/-- Formal branches of a finite projection. A single list of
functions on the base must give the chosen variables at every point
of the fibre. No simultaneous splitting of the product is required. -/
theorem graphs_of_finite [IsAlgClosed k] [Algebra.FiniteType k B]
    [Algebra.FiniteType k A] [Finite ι] (f : B →ₐ[k] A) (p : B →ₐ[k] k)
    (hf : f.toRingHom.Finite) (hi : Function.Injective f)
    {s : B} (hs : Function.Surjective (Localization.awayMap f.toRingHom s))
    (hd : Function.Injective x) (hx : ∀ y : A →ₐ[k] k, y.comp f = p ↔ ∃ i, x i = y)
    (e : ∀ i, AdicCompletion (RingHom.ker (x i).toRingHom) A ≃ₐ[k] MvPowerSeries σ k)
    {w : σ → B} (hw : ∀ j, w j ∈ RingHom.ker p.toRingHom)
    (hw' : ∀ j i, e i (of _ _ (f (w j))) = MvPowerSeries.X j)
    (hs' : ∀ i, e i (of _ _ (f s)) ≠ 0) :
    ∃ u : AdicCompletion (RingHom.ker p.toRingHom) B →ₐ[k] (ι → MvPowerSeries σ k),
      (∀ b i, u (of _ _ b) i = e i (of _ _ (f b))) ∧ Function.Injective u ∧
      (∃ n, power_bound u.toRingHom (of _ _ s) n) ∧
      Function.Bijective (Localization.awayMap u.toRingHom (of _ _ s)) ∧
      minimalPrimes (AdicCompletion (RingHom.ker p.toRingHom) B) =
        Set.range (graph_kernel u.toRingHom) ∧
      Function.Injective (graph_kernel u.toRingHom) ∧
      (⨅ i, graph_kernel u.toRingHom i) = ⊥ ∧
      (∀ i, Function.Surjective (fun a ↦ u a i)) ∧
      ∃ g : MvPowerSeries σ k →ₐ[k] AdicCompletion (RingHom.ker p.toRingHom) B,
        (∀ j, g (MvPowerSeries.X j) = of _ _ (w j)) ∧
        common_section u.toRingHom g.toRingHom ∧ g.toRingHom.Finite := by
  obtain ⟨v,hv,hv',⟨n,hn⟩,_⟩ := completed_image f p hf hi hs hd hx
  let g := AlgEquiv.piCongrRight (A₂ := fun _ ↦ MvPowerSeries σ k) e
  let u := g.toAlgHom.comp v
  have hu : Function.Injective u := g.injective.comp hv'
  have he : power_bound u.toRingHom (of _ _ s) n := hn.transport g.toRingEquiv
  have hu' (b : B) i : u (of _ _ b) i = e i (of _ _ (f b)) := by
    change e i (v (of _ _ b) i) = _
    rw [hv]
  refine ⟨u,hu',hu,⟨n,he⟩,he.bijective_away hu,graph_components hu ⟨n,he⟩ ?_ hw ?_⟩
  · intro i
    rw [hu']
    exact hs' i
  · intro j i
    rw [hu',hw']

end BMSZ.Orbit.Eigenflag
