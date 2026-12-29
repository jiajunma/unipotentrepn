import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.CompletionPointed
import CombUnipotent.Orbit.Eigenflag.CompletedCentralAgreement
import CombUnipotent.Orbit.Eigenflag.LocalBranches

/-! # Common scalar-zero restriction of all completed branches -/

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

variable [Finite δ] {ι : Type*}
  {v : image_completion T xs k b →ₐ[ℂ] (ι → MvPowerSeries (Option δ) ℂ)}

/-- All the series-valued maps with these coordinates give the
same map after the original scalar is set to zero. -/
theorem branches_specialize
    (hp : Partition o xs) (he : C.ε = if o then 1 else -1)
    (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs [k]))
    (hq : ∀ x : orbit_directions C T, q ⟨x,directions_le ht x.prop⟩ = x)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W)
    (hv : ∀ i P, v (image_class T xs k b (W i)) P = MvPowerSeries.X i) (P Q : ι) :
    (scalar_zero none).comp ((Pi.evalAlgHom ℂ _ P).comp v) =
      (scalar_zero none).comp ((Pi.evalAlgHom ℂ _ Q).comp v) := by
  have := origin_complete (K := ℂ) (σ := Option δ)
  refine completed_central_agreement hp he ht hc hq hw
    (completion_pointed (IsNoetherian.noetherian _) (origin _ ℂ) _)
    (completion_pointed (IsNoetherian.noetherian _) (origin _ ℂ) _) ?_ ?_
  · change scalar_zero none (v _ P) = 0
    rw [hv,scalar_zero_iff]
  · intro i
    change scalar_zero none (v _ P) = scalar_zero none (v _ Q)
    rw [hv,hv]

/-- In the geometric graph family, the difference of any two
restrictions is divisible by the distinguished series variable,
even for classes represented only in the completion. -/
theorem branches_agree_mod_scalar
    (hp : Partition o xs) (he : C.ε = if o then 1 else -1)
    (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs [k]))
    (hq : ∀ x : orbit_directions C T, q ⟨x,directions_le ht x.prop⟩ = x)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W)
    (hv : GraphFamily v (fun i ↦ image_class T xs k b (W i)) (image_class T xs k b (W none)))
    (a : image_completion T xs k b) (P Q : ι) :
    MvPowerSeries.X none ∣ v a P - v a Q :=
  (scalar_zero_sub _ _ _).mp
    (DFunLike.congr_fun (branches_specialize hp he ht hc hq hw hv.coordinates P Q) a)

end BMSZ.Orbit.Eigenflag
