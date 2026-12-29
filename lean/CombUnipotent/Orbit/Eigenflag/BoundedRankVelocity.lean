import CombUnipotent.Orbit.Eigenflag.ChartSeparation
import CombUnipotent.Orbit.Eigenflag.OrbitVelocity

/-! # Tangent directions on a power-rank bounded locus -/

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

/-- Every dual vector on a reduced locus satisfying the ambient
power bounds satisfies the corresponding first-order minor tests. -/
theorem bounded_rank_velocity
    (h : ∀ y ∈ S, ∀ n, powerRank (T + y.1.val) n ≤ powerRank T n)
    (ha : polynomial_velocity (vanishing_set b S) a) :
    rank_velocity T (affine_direction b a).1.val := by
  have hm := vector_value.linear b ha.1 (C.g.subtype ∘ₗ LinearMap.fst ℂ _ ℂ)
  have ht := (vector_value.const b a T).add hm
  intro n
  have hd := (ht.pow n).minors ha (n := powerRank T n) (fun z hz ↦ h z hz n)
  simpa only [LinearMap.comp_apply,LinearMap.fst_apply,Submodule.subtype_apply,
    Prod.fst_zero,Submodule.coe_zero,add_zero,zero_add] using hd

/-- At a nilpotent matrix the matrix component of each such
velocity belongs to the orbit tangent space. -/
theorem bounded_orbit_velocity (ht : T ∈ C.g) (hn : IsNilpotent T)
    (h : ∀ y ∈ S, ∀ n, powerRank (T + y.1.val) n ≤ powerRank T n)
    (ha : polynomial_velocity (vanishing_set b S) a) :
    (affine_direction b a).1.val ∈ orbit_directions C T := by
  obtain ⟨D,hD,hd⟩ := (orbit_velocity_iff ht hn).mp
    ⟨(affine_direction b a).1.prop,bounded_rank_velocity h ha⟩
  exact ⟨D,hD,hd.symm⟩

end BMSZ.Orbit.Eigenflag
