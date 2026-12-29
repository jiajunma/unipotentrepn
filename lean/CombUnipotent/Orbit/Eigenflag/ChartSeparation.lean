import CombUnipotent.Orbit.Eigenflag.ChartTangent

/-! # Projected matrix and parameter separate dual points of the incidence -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {σ : Type*} [Finite σ] {e : ChartSpace C P ≃ₗ[ℂ] (σ → ℂ)}
  {a : σ → TrivSqZeroExt ℂ ℂ} {h : quotient_section P r}

/-- The projected coordinates distinguish the solutions of
the full linear system. -/
theorem chart_unique (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    {q : C.g →ₗ[ℂ] orbit_directions C T}
    (hq : ∀ u : orbit_directions C T, q ⟨u,directions_le ht u.prop⟩ = u)
    {z y : ChartSpace C P}
    (hz : tangent_equations C T P xs z.1.val z.2.1 z.2.2)
    (hy : tangent_equations C T P xs y.1.val y.2.1 y.2.2)
    (hd : chart_projection P q z = chart_projection P q y) : z = y := by
  have hu : q z.1 = q y.1 := congrArg Prod.fst hd
  have hs : z.2.1 = y.2.1 := congrArg Prod.snd hd
  have hx := coordinates_unique hp hk h₂ he ht hc hP q hq (q y.1) y.2.1
  rw [hs] at hz
  have hzy : (z.1,z.2.2) = (y.1,y.2.2) := hx.unique ⟨hz,hu⟩ ⟨hy,rfl⟩
  exact Prod.ext (Prod.mk.inj hzy).1 (Prod.ext hs (Prod.mk.inj hzy).2)

/-- The tangent-separation hypothesis of the completed chart theorem
for the vanishing ideal of the reduced incidence. -/
theorem chart_separation (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    {q : C.g →ₗ[ℂ] orbit_directions C T}
    (hq : ∀ u : orbit_directions C T, q ⟨u,directions_le ht u.prop⟩ = u)
    {τ : Type*} {v : (orbit_directions C T × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
    {W : τ → MvPolynomial σ ℂ} (hw : linear_model e v (chart_projection P q) W)
    (a b : σ → TrivSqZeroExt ℂ ℂ)
    (ha : polynomial_velocity (vanishing_set e (chart_points C T xs k h)) a)
    (hb : polynomial_velocity (vanishing_set e (chart_points C T xs k h)) b)
    (hd : ∀ i, MvPolynomial.aeval a (W i) = MvPolynomial.aeval b (W i)) : a = b :=
  affine_direction_injective ha.1 hb.1 <|
    chart_unique hp hk h₂ he ht hc hP hq
      (chart_tangent ht hP.2.1 ha) (chart_tangent ht hP.2.1 hb)
      (hw.projected ha.1 hb.1 hd)

end BMSZ.Orbit.Eigenflag
