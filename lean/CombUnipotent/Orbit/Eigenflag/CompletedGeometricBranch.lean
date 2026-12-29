import CombUnipotent.Orbit.Eigenflag.CompletedBranchModel
import CombUnipotent.Orbit.Eigenflag.BaseCoordinateClasses
import CombUnipotent.Orbit.Eigenflag.CompletedParameter

/-! # The scalar has order one on each actual incidence branch -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}


open MvPolynomial

variable {τ σ ι : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)}
  {y : ChartSpace C P}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}


open AdicCompletion

variable {t : MvPolynomial τ ℂ}

variable {δ : Type}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

/-- In the actual localized incidence algebra the scalar has
order one at the geometric point. The same coordinates work for
every representative of the projected orbit functions. -/
theorem completed_geometric_branch [Finite σ] [Finite τ] [Finite δ]
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hl : separates_plane P L) (hz : plane_line P (d.symm z)) (hn : d.symm z L = 1)
    {χ : slice_open T xs b d L t →ₐ[ℂ] ℂ}
    (hχ : ∀ f, χ (slice_class T xs b d L t f) = cone_eval (aeval (b 0)) z f)
    (hq : ∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a)
    (u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ))
    {s : MvPolynomial τ ℂ} (hs : ∀ a, aeval (b a) s = a.2) :
    ∃ g : AdicCompletion (RingHom.ker χ.toRingHom) (slice_open T xs b d L t) ≃ₐ[ℂ]
        MvPowerSeries (Option δ) ℂ,
      g (of _ _ (open_pullback T xs b d L t (projected_class T xs k b t s))) =
        MvPowerSeries.X none ∧
      (g (of _ _ (open_pullback T xs b d L t (projected_class T xs k b t s)))).order = 1 ∧
      ∀ (i : δ) (f : MvPolynomial τ ℂ), (∀ a, aeval (b a) f = u (q a.1) i) →
        g (of _ _ (open_pullback T xs b d L t (projected_class T xs k b t f))) =
          MvPowerSeries.X (some i) := by
  obtain ⟨W,hw⟩ := linear_model_exists b (parameter_coordinates u) (orbit_base_projection q)
  obtain ⟨g,hg⟩ := completed_branch_model hp hk h₂ he ht hc hP hl hz hn hχ hq hw
  rw [base_model_scalar hw hs]
  refine ⟨g,hg none,?_,fun i f hf ↦ ?_⟩
  · rw [hg,MvPowerSeries.X,MvPowerSeries.order_monomial_of_ne_zero one_ne_zero,
      Finsupp.degree_single,Nat.cast_one]
  · rw [base_model_orbit hw i hf,hg]

end BMSZ.Orbit.Eigenflag
