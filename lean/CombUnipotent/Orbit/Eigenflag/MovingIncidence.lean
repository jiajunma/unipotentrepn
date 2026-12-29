import CombUnipotent.Orbit.Eigenflag.PencilIncidence
import CombUnipotent.Orbit.Eigenflag.ProjectedFamily

/-! # Transport of the entire incidence by Cayley isometries -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {H : Module.End ℂ V} {d : Parameters C T →ₗ[ℂ] Module.End ℂ V}
  {σ : Type*} {e : Parameters C T ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

theorem incidence.transport {s : ℂ} (h : incidence C xs k T s P)
    {f : V ≃ₗ[ℂ] V} (hf : f ∈ C.isometryGroup) :
    incidence C xs k (f.conj T) s (P.map f.toLinearMap) := by
  have hi (x) : (f.conj T) (f x) = f (T x) := by
    change f (T (f.symm (f x))) = _
    rw [f.symm_apply_apply]
  refine ⟨skew_transport (D := C) (f := f) h.1 hf,h.2.1.map (f := f) hf,
    (f.finrank_map_eq P).trans h.2.2.1,?_,fun i ↦ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change f.conj T (f x) = s • f x
    rw [hi,h.2.2.2.1 x hx,map_smul]
  · rw [residualRank,map_perp hf,map_intertwine hi,modDim_equiv]
    exact h.2.2.2.2 i

theorem moving_incidence [Finite σ] (e : Parameters C T ≃ₗ[ℂ] (σ → ℂ))
    (ht : T ∈ C.g) (hp : admissible C T xs k P)
    (hh : parameter_direction C P H) (hd : lifts_directions C T d) :
    near_zero e (fun y ↦ incidence C xs k (moving_matrix T H d y) y.2
      (P.map (motion d y))) := by
  refine (motion_isometric (C := C) e (fun y ↦ (hd y).1)).mono (fun y hy ↦ ?_)
  rw [moving_matrix,conjugated_equiv hy.1]
  exact (incidence_pencil ht hp hh y.2).transport (f := unit_equiv hy.1) hy.2

end BMSZ.Orbit.Eigenflag
