import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.Orbit.Eigenflag.CartanGraphLength
import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs
import CombUnipotent.Orbit.Eigenflag.FixedPrimeCount

/-! # Affine module lengths at a signed top point in the eigenflag image -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial
open ClassicalSpace.PolarOrbit SYD BMSZ.Analysis
open scoped Pointwise TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ}
    {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
    {s : Kind} {E : SYD} {D : ILS} {t : MvPolynomial τ ℂ}
    {A P N : Type} [CommRing A] [Algebra (MvPolynomial τ ℂ) A]
    [AddCommGroup P] [Module (MvPolynomial τ ℂ) P] [Module.Finite (MvPolynomial τ ℂ) P]
    [AddCommGroup N] [Module (MvPolynomial τ ℂ) N] [Module A N]
    [IsScalarTower (MvPolynomial τ ℂ) A N]

local notation "Fₛ" => FractionRing (MvPowerSeries Unit ℂ)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2400000 in
/-- The completed image, Cartan equations, fixed components, positive
coordinates and transverse affine characters are constructed at the given
signed point. The length statement applies to any finite ambient module
with regular parameter and free layers on the central orbit. -/
theorem signed_affine_length (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D)
    (hs : ∀ y, aeval (b y) t = y.2)
    [IsLocalization.Away t A] (f : P →ₗ[MvPolynomial τ ℂ] N)
    [IsLocalizedModule (Submonoid.powers t) f] :
    let B := image_completion T (cols E) k b
    let a := image_class T (cols E) k b
    let I := cartan_equations T (cols E) k b
    let z := Ideal.Quotient.mk I (a t)
    letI := ((Ideal.Quotient.mk I).comp a.toRingHom).toAlgebra
    ∃ (e : B ≃ₐ[ℂ] B) (π : Equiv.Perm (minimalPrimes B))
      (n m : ℕ) (q : C.g →ₗ[ℂ] orbit_directions C T)
      (u : orbit_directions C T ≃ₗ[ℂ] (Fin n ⊕ Fin m → ℂ))
      (W : Option (Fin n ⊕ Fin m) → MvPolynomial τ ℂ)
      (v : B →ₐ[ℂ] (central_planes C T (cols E) k →
        MvPowerSeries (Option (Fin n ⊕ Fin m)) ℂ))
      (L : minimalPrimes B ≃ central_planes C T (cols E) k)
      (g : MvPowerSeries (Option (Fin n)) ℂ →ₐ[ℂ] image_completion T (cols E) k b)
      (fin : Fintype {p // π p = p}),
      letI := fin
      let w := positive_branches v L π
      let u₀ := ((Ideal.Quotient.mk I).comp g.toRingHom).comp
        (orbit_section (Fin n)).toRingHom
      let M := (image_completion T (cols E) k b ⧸ I) ⊗[MvPolynomial τ ℂ] P
      let Q := M ⧸ (z • (⊤ : Submodule (image_completion T (cols E) k b ⧸ I) M))
      cartan_action T (cols E) k b e ∧ Function.Involutive π ∧
      (∀ p, (π p).val = p.val.comap e.toRingEquiv.toRingHom) ∧
      {p | π p = p}.ncard =
        (if exceptional (orthogonal s) k (cols E) then
          (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0) else 1) ∧
      linear_model b (parameter_coordinates u) (orbit_base_projection q) W ∧
      W none = t ∧ GraphFamily v (fun i ↦ a (W i)) (a t) ∧
      (∀ p, graph_kernel v.toRingHom (L p) = p.val) ∧
      common_section w.toRingHom g.toRingHom ∧ g (MvPowerSeries.X none) = a t ∧
      (∀ i, g (MvPowerSeries.X (some i)) = a (W (some (.inl i)))) ∧
      ∀ (J : Ideal (B ⧸ I)) (l : ℕ) (d : ℕ → ℕ),
        (∀ x : M, z • x = 0 → x = 0) →
        J ^ l • (⊤ : Submodule (B ⧸ I) Q) = ⊥ →
        (∀ j < l, Nonempty (affine_layer_basis P
          ((Ideal.Quotient.mk I).comp a.toRingHom) u₀ z J j (d j))) →
        ∃ ψ : {p // π p = p} → A →+* Fₛ,
          (∀ i r, ψ i (algebraMap (MvPolynomial τ ℂ) A r) =
            transverse_series (Fin n) (w (a r) i)) ∧
          (∀ ψ' : {p // π p = p} → A →+* Fₛ,
            (∀ i r, ψ' i (algebraMap (MvPolynomial τ ℂ) A r) =
              transverse_series (Fin n) (w (a r) i)) → ψ' = ψ) ∧
          ∑ j ∈ Finset.range l, d j = ∑ i, puncture_rank N (ψ i) := by
  obtain ⟨e, ha, π, hinv, hπ⟩ := completed_cartan (cols E) k b ht
  obtain ⟨n, m, q, u, W, v, L, r, hw, h₀, hv, hL, hb, hj, hk, _,
      ⟨g, hg, hfin, hz, hx⟩, _⟩ :=
    symmetric_graphs hp.typed.partition hp.positive (permitted_second hp)
      hr.sign ht hc ha hπ hs
  let B := image_completion T (cols E) k b
  let a := image_class T (cols E) k b
  let I := cartan_equations T (cols E) k b
  let _ := ((Ideal.Quotient.mk I).comp a.toRingHom).toAlgebra
  have := (central_planes_nonempty_finite hp.typed.partition hp.positive
    (permitted_second hp) hr.sign ht.1 hc).2
  have : Finite (minimalPrimes B) := Finite.of_equiv _ L.symm
  let fin := Fintype.ofFinite {p // π p = p}
  refine ⟨e, π, n, m, q, u, W, v, L, g, fin, ha, hinv, hπ,
    fixed_prime_count hr hp ht hc hf ha hπ, hw, h₀, hv, hL, hg, hz, hx, ?_⟩
  intro J l d hreg hnil hbase
  exact cartan_graph_length (Fin n) (C := A) (s := t) I hg hz hb hj hk hfin
    rfl f hreg J l d hnil hbase

end BMSZ.Orbit.Eigenflag
