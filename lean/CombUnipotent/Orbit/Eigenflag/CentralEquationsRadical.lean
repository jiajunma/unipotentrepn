import CombUnipotent.Orbit.Eigenflag.CentralLocusTangent
import CombUnipotent.Orbit.Eigenflag.ImageEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # The radical comparison for the actual scalar-zero locus -/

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

/-- The scheme fibre and its reduction have the same points.
Nullstellensatz supplies the radical inclusion needed when the
target has no nilpotents. -/
theorem central_equations_radical (xs : DualPart) (k : ℕ) (ht : T ∈ C.g)
    (hs : ∀ y, aeval (b y) s = y.2) :
    Ideal.span (vanishing_set b (central_locus C T xs k)) ≤
      (image_equations T xs k b ⊔ Ideal.span {s}).radical := by
  apply radical_of_points ℂ
  intro x hx
  obtain ⟨hi,hx⟩ := sup_le_iff.mp hx
  have hx' : x s = 0 := hx (Ideal.subset_span (Set.mem_singleton s))
  have hz : (base_pair b x).2 = 0 := by
    rw [← hs,eval_base_pair,hx']
  have hy : base_pair b x ∈ central_locus C T xs k :=
    ⟨(image_point ht).mp hi,hz⟩
  apply Ideal.span_le.mpr
  intro p hp
  have hv := hp _ hy
  rw [eval_base_pair] at hv
  exact hv

/-- A map to a reduced algebra killing the image equations and
the scalar descends through the full central vanishing ideal. -/
theorem central_equations_le_ker [IsReduced D] (ht : T ∈ C.g)
    (hs : ∀ y, aeval (b y) s = y.2) {g : MvPolynomial τ ℂ →ₐ[ℂ] D}
    (hg : image_equations T xs k b ≤ RingHom.ker g.toRingHom) (hz : g s = 0) :
    Ideal.span (vanishing_set b (central_locus C T xs k)) ≤ RingHom.ker g.toRingHom := by
  have hm : image_equations T xs k b ⊔ Ideal.span {s} ≤ RingHom.ker g.toRingHom :=
    sup_le hg (Ideal.span_le.mpr (by rintro _ (rfl : _ = s); exact hz))
  intro a ha
  obtain ⟨n,hn⟩ := central_equations_radical xs k ht hs ha
  have h : g (a^n) = 0 := hm hn
  rw [map_pow] at h
  exact IsNilpotent.eq_zero ⟨n,h⟩

end BMSZ.Orbit.Eigenflag
