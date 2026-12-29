import CombUnipotent.Orbit.Eigenflag.GeometricCoordinateFamily
import CombUnipotent.Orbit.Eigenflag.GraphsOfFinite
import CombUnipotent.Orbit.Eigenflag.FiniteImageInclusion
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # Completed inclusion on the principal open with a common chart -/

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

variable [Finite τ] [Finite σ] [Finite δ]

/-- Inclusion of the completed coordinate ring on the chosen
principal open, with its actual coordinate classes. -/
theorem open_graph_inclusion
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (h : separates_over T xs b L t) (hr : aeval (b 0) t = 1)
    (hf : (open_pullback T xs b d L t).toRingHom.Finite)
    (hi : Function.Injective (open_pullback T xs b d L t))
    (hs : bijective_over (open_pullback T xs b d L t).toRingHom
      (projected_class T xs k b t (W none)))
    (hq : ∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    ∃ (p : projected_open T xs k b t →ₐ[ℂ] ℂ)
      (v : AdicCompletion (RingHom.ker p.toRingHom) (projected_open T xs k b t) →ₐ[ℂ]
        (central_planes C T xs k → MvPowerSeries (Option δ) ℂ)),
      (∀ f, p (projected_class T xs k b t f) = aeval (b 0) f) ∧
      Function.Injective v ∧
      (∃ n, power_bound v.toRingHom (of _ _ (projected_class T xs k b t (W none))) n) ∧
      ∀ i P, v (of _ _ (projected_class T xs k b t (W i))) P = MvPowerSeries.X i := by
  obtain ⟨p,χ,g,hp',hj,hx,hg⟩ := geometric_coordinate_family hp hk h₂ he ht hc h hr d hq hw
  let w := (projected_class T xs k b t) ∘ W
  have hw' (i) : w i ∈ RingHom.ker p.toRingHom := (hp' (W i)).trans (base_model_zero hw i)
  have hn : (MvPowerSeries.X none : MvPowerSeries (Option δ) ℂ) ≠ 0 := by
    classical
    intro hz
    have ha := congrArg (MvPowerSeries.coeff (Finsupp.single none 1)) hz
    simp [MvPowerSeries.coeff_X] at ha
  let : Finite (central_planes C T xs k) := (central_planes_nonempty_finite hp hk h₂ he ht hc).2
  obtain ⟨v,hv,hv',hn',_⟩ := graphs_of_finite (open_pullback T xs b d L t) p hf hi
    hs.2 hj hx g hw' hg (fun P ↦ by rw [hg]; exact hn)
  exact ⟨p,v,hp',hv',hn',fun i P ↦ (hv (w i) P).trans (hg i P)⟩

end BMSZ.Orbit.Eigenflag
