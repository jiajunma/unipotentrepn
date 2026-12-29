import CombUnipotent.Orbit.Eigenflag.BoundedRankVelocity
import CombUnipotent.Orbit.Eigenflag.OrbitBaseProjection

/-! # The orbit projection separates the bounded tangent locus -/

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

/-- The projection to orbit directions and the scalar separates
the dual-number points of the full reduced power-rank locus. -/
theorem bounded_tangent_separation (ht : T ∈ C.g) (hn : IsNilpotent T)
    (h : ∀ y ∈ S, ∀ n, powerRank (T + y.1.val) n ≤ powerRank T n)
    (hq : ∀ x : orbit_directions C T, q ⟨x,directions_le ht x.prop⟩ = x)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W)
    (ha : polynomial_velocity (vanishing_set b S) a)
    (hc : polynomial_velocity (vanishing_set b S) c)
    (he : ∀ i, aeval a (W i) = aeval c (W i)) : a = c := by
  have hd := hw.projected ha.1 hc.1 he
  have hm (x : C.g) (hx : x.val ∈ orbit_directions C T) : (q x).val = x.val :=
    congrArg Subtype.val (hq ⟨x.val,hx⟩)
  apply affine_direction_injective (e := b) ha.1 hc.1
  apply Prod.ext
  · apply Subtype.ext
    have hq' : q (affine_direction b a).1 = q (affine_direction b c).1 :=
      congrArg Prod.fst hd
    rw [← hm _ (bounded_orbit_velocity ht hn h ha),
      ← hm _ (bounded_orbit_velocity ht hn h hc),hq']
  · exact congrArg (fun z : Parameters C T ↦ z.2) hd

end BMSZ.Orbit.Eigenflag
