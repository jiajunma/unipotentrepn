import CombUnipotent.Orbit.Eigenflag.CentralEquationsRadical
import CombUnipotent.Orbit.Eigenflag.CompletedPointAgreement

/-! # Agreement on ambient polynomials through the reduced central locus -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ δ : Type} [Finite τ]
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {S : Set (C.g × ℂ)}
  {a c : τ → TrivSqZeroExt ℂ ℂ}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

variable {D : Type} [CommRing D] [Algebra ℂ D] {J : Ideal D}
  {s : MvPolynomial τ ℂ}

variable {g l : MvPolynomial τ ℂ →ₐ[ℂ] D}

omit [FiniteDimensional ℂ V] [Finite τ] in
/-- Pointedness descends to a quotient by equations through
which the homomorphism factors. -/
theorem pointed_pullback {I : Ideal (MvPolynomial τ ℂ)}
    {p : MvPolynomial τ ℂ ⧸ I →ₐ[ℂ] ℂ}
    (hp : ∀ f, p (Ideal.Quotient.mk I f) = aeval (b 0) f)
    (hi : I ≤ RingHom.ker g.toRingHom)
    (hg : ∀ f, aeval (b 0) f = 0 → g f ∈ J) :
    ∀ z ∈ RingHom.ker p.toRingHom, image_pullback g hi z ∈ J := by
  intro z hz
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hg f ((hp f).symm.trans hz)

/-- Comparison on every ambient polynomial in a reduced
separated target when both maps kill the scalar. -/
theorem central_polynomial_agreement [IsReduced D] [IsHausdorff J D]
    (hp : Partition o xs) (he : C.ε = if o then 1 else -1)
    (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs [k]))
    (hq : ∀ x : orbit_directions C T, q ⟨x,directions_le ht x.prop⟩ = x)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W)
    (hg : image_equations T xs k b ≤ RingHom.ker g.toRingHom)
    (hl : image_equations T xs k b ≤ RingHom.ker l.toRingHom)
    (hg' : ∀ f, aeval (b 0) f = 0 → g f ∈ J)
    (hl' : ∀ f, aeval (b 0) f = 0 → l f ∈ J)
    (hs : g (W none) = 0) (hw' : ∀ i, g (W i) = l (W i)) : g = l := by
  have hs' : ∀ y, aeval (b y) (W none) = y.2 := hw none
  have hi := central_equations_le_ker ht hs' hg hs
  have hj := central_equations_le_ker ht hs' hl ((hw' none).symm.trans hs)
  obtain ⟨p,hp',ht'⟩ := central_locus_tangent hp he ht hc hq hw
  have hv : image_pullback g hi = image_pullback l hj := by
    refine ht'.agree (pointed_pullback hp' hi hg') (pointed_pullback hp' hj hl') ?_
    ext i : 1
    simp only [AlgHom.comp_apply, equation_coordinates, aeval_X]
    exact hw' i
  exact AlgHom.ext fun f ↦ DFunLike.congr_fun hv (Ideal.Quotient.mk _ f)

end BMSZ.Orbit.Eigenflag
