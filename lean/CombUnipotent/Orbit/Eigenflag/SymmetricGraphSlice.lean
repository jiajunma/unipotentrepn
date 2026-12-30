import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs
import CombUnipotent.Orbit.Eigenflag.CartanBaseChange

/-! # A transverse field-valued slice of the actual Cartan quotient -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open scoped TensorProduct
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}
  {π : Equiv.Perm (minimalPrimes (image_completion T xs k b))}

/-- After killing any number of orbit coordinates the components are
still indexed by the fixed completed primes. The field need not be
flat over the positive power series ring. -/
theorem symmetric_graph_slice
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs))
    (ha : cartan_action T xs k b e)
    (hπ : ∀ p, (π p).val = p.val.comap e.toRingEquiv.toRingHom)
    {s : MvPolynomial τ ℂ} (hs : ∀ y, aeval (b y) s = y.2) :
    let z := image_class T xs k b s
    let J := cartan_equations T xs k b
    ∃ (n m : ℕ) (q : C.g →ₗ[ℂ] orbit_directions C T)
      (u : orbit_directions C T ≃ₗ[ℂ] (Fin n ⊕ Fin m → ℂ))
      (W : Option (Fin n ⊕ Fin m) → MvPolynomial τ ℂ)
      (v : image_completion T xs k b →ₐ[ℂ]
        (central_planes C T xs k → MvPowerSeries (Option (Fin n ⊕ Fin m)) ℂ))
      (L : minimalPrimes (image_completion T xs k b) ≃ central_planes C T xs k)
      (N : ℕ),
      let d := positive_branches v L π
      linear_model b (parameter_coordinates u) (orbit_base_projection q) W ∧
      W none = s ∧ GraphFamily v (fun i ↦ image_class T xs k b (W i)) z ∧
      (∀ p, graph_kernel v.toRingHom (L p) = p.val) ∧
      power_bound d.toRingHom z N ∧ J ≤ RingHom.ker d.toRingHom ∧
      (∀ x, d x = 0 → z ^ (N+N) * x ∈ J) ∧
      (∀ a i j, MvPowerSeries.X none ∣ d a i - d a j) ∧
      ∃ g : MvPowerSeries (Option (Fin n)) ℂ →ₐ[ℂ] image_completion T xs k b,
        common_section d.toRingHom g.toRingHom ∧
        ((Ideal.Quotient.mkₐ ℂ J).comp g).toRingHom.Finite ∧
        g (MvPowerSeries.X none) = z ∧
        (∀ i, g (MvPowerSeries.X (some i)) = image_class T xs k b (W (some (.inl i)))) ∧
        ∀ (K : Type) [Field K] [Algebra (MvPowerSeries (Option (Fin n)) ℂ) K],
        algebraMap (MvPowerSeries (Option (Fin n)) ℂ) K (MvPowerSeries.X none) ≠ 0 →
        letI := ((Ideal.Quotient.mk J).comp g.toRingHom).toAlgebra
        ∃ E : K ⊗[MvPowerSeries (Option (Fin n)) ℂ] (image_completion T xs k b ⧸ J) ≃ₐ[K]
            ({p // π p = p} → K), ∀ a i,
          E (1 ⊗ₜ[MvPowerSeries (Option (Fin n)) ℂ] Ideal.Quotient.mk J a) i =
            algebraMap (MvPowerSeries (Option (Fin n)) ℂ) K (d a i) := by
  obtain ⟨n,m,q,u,W,v,L,N,hw,h₀,hv,hL,hb,hj,hr,hres,⟨g,hg,hf,hz,hx⟩,_⟩ :=
    symmetric_graphs hp hk h₂ he ht hc ha hπ hs
  have := (central_planes_nonempty_finite hp hk h₂ he ht.1 hc).2
  have : Finite (minimalPrimes (image_completion T xs k b)) := Finite.of_equiv _ L.symm
  refine ⟨n,m,q,u,W,v,L,N,hw,h₀,hv,hL,hb,hj,hr,hres,g,hg,hf,hz,hx,?_⟩
  intro K _ _ hn
  exact cartan_base_change hg hz hb hj hr K hn

end BMSZ.Orbit.Eigenflag
