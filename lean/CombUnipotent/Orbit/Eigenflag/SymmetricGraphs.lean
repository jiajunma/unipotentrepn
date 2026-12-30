import CombUnipotent.Orbit.Eigenflag.PositiveComparison
import CombUnipotent.Orbit.Eigenflag.FinitePositiveSection
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.SignedBranchModel
import CombUnipotent.Orbit.Eigenflag.BranchesSpecialize

/-! # Integral Cartan branches in the actual completed eigenflag image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}
  {π : Equiv.Perm (minimalPrimes (image_completion T xs k b))}

/-- On the actual fixed scheme, evaluation at the surviving prime
components has bounded kernel and cokernel. Its values agree modulo
the scalar even on arbitrary elements of the completed image. -/
theorem symmetric_graphs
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
      (∃ g : MvPowerSeries (Option (Fin n)) ℂ →ₐ[ℂ] image_completion T xs k b,
        common_section d.toRingHom g.toRingHom ∧
        ((Ideal.Quotient.mkₐ ℂ J).comp g).toRingHom.Finite ∧
        g (MvPowerSeries.X none) = z ∧
        ∀ i, g (MvPowerSeries.X (some i)) = image_class T xs k b (W (some (.inl i)))) ∧
      ∃ F : Localization.Away (Ideal.Quotient.mk J z) ≃+*
          ({p // π p = p} → Localization.Away
            (MvPowerSeries.X none : MvPowerSeries (Option (Fin n)) ℂ)),
        ∀ a (p : {p // π p = p}),
          F (algebraMap _ _ (Ideal.Quotient.mk J a)) p =
            algebraMap (MvPowerSeries (Option (Fin n)) ℂ) _ (d a p) := by
  obtain ⟨n,m,q,u,W,v,hq,hw,h₀,hv,hz,hP,hN⟩ :=
    signed_branch_model hp hk h₂ he ht hc ha hs
  have := (central_planes_nonempty_finite hp hk h₂ he ht.1 hc).2
  have := graph_noetherian hv
  have h₁ := congrArg (image_class T xs k b) h₀
  obtain ⟨L,N,hL,hb,hj,hr,hF⟩ :=
    positive_comparison (e := e.toAlgHom) (π := π) hv hπ h₁ hz hP hN
  dsimp only
  rw [cartan_equations_eq ha]
  refine ⟨n,m,q,u,W,v,L,N,hw,h₀,hv,hL,hb,hj,hr,?_,?_,hF⟩
  · have hh := hv
    rw [← h₁] at hh
    exact positive_branch_residue L
      (branches_agree_mod_scalar hp he ht.1 (top_columns hp hk h₂ hc) hq hw hh)
  · obtain ⟨_,_,_,_,_,_,_,hg⟩ :=
      signed_graph_action (e := e.toAlgHom) (π := π) hv hπ h₁ hz hP hN
    obtain ⟨g,hg',hgc,hgf⟩ := hv.finite_section
    have hfin := finite_positive_section (g := g) (e := e.toAlgHom) hgf (hg g hgc)
    refine ⟨g.comp (positive_section (Fin n) (Fin m)),?_,
      hfin,?_,fun i ↦ ?_⟩
    · intro a p
      change positive_restriction _ _ (v (g (positive_section _ _ a)) (L p.val)) = a
      have h (x i) : v (g x) i = x := hgc x i
      rw [h]
      exact positive_restriction_section _ _ a
    · rw [AlgHom.comp_apply,positive_section_X,hg']
      exact h₁
    · rw [AlgHom.comp_apply,positive_section_X,hg']
      rfl

end BMSZ.Orbit.Eigenflag
