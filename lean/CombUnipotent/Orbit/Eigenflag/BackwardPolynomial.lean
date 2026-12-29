import CombUnipotent.Orbit.Eigenflag.GraphCentre
import CombUnipotent.Orbit.Eigenflag.SliceKernel

/-! # Linear polynomial inverse in arbitrary affine coordinates -/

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

theorem relative_linear [Finite σ] (τ : Type) (l : Dual ℂ (σ → ℂ)) :
    ∃ q : MvPolynomial σ (MvPolynomial τ ℂ),
      ∀ (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) z, cone_eval x z q = l z := by
  let _ := Fintype.ofFinite σ
  refine ⟨∑ i, X i * MvPolynomial.C (MvPolynomial.C (l (Pi.basisFun ℂ σ i))),fun x z ↦ ?_⟩
  simp only [map_sum,map_mul,cone_eval_X,cone_eval_C,
    show ∀ c : ℂ, x (MvPolynomial.C c) = c from fun c ↦ x.commutes c]
  exact linear_coordinate_sum l z

/-- Every linear coordinate of the graph chart pulls back to a
relative polynomial. This formula is valid on the entire affine
ambient space of the slice. -/
theorem slice_backward_polynomial [Finite τ] [Finite σ]
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)) (i : ι) :
    ∃ q : MvPolynomial σ (MvPolynomial τ ℂ),
      ∀ (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) z, cone_eval x z q = e (slice_backward b d P L (x,z)) i := by
  let l := LinearMap.proj i ∘ₗ e.toLinearMap
  let F : C.g × ℂ →ₗ[ℂ] ChartSpace C P :=
    (LinearMap.fst ℂ _ _).prod ((LinearMap.snd ℂ _ _).prod 0)
  let G : (σ → ℂ) →ₗ[ℂ] ChartSpace C P :=
    (0 : (σ → ℂ) →ₗ[ℂ] C.g).prod ((0 : (σ → ℂ) →ₗ[ℂ] ℂ).prod
      (tensor_coordinate P L ∘ₗ d.symm.toLinearMap))
  obtain ⟨u,hu⟩ := base_linear_exists b (l ∘ₗ F)
  obtain ⟨v,hv⟩ := relative_linear τ (l ∘ₗ G)
  refine ⟨MvPolynomial.C u + v,fun x z ↦ ?_⟩
  rw [map_add,cone_eval_C,hu,hv]
  have he : F (base_pair b x) + G z = slice_backward b d P L (x,z) := by
    simp [F,G,slice_backward]
  exact (map_add l (F (base_pair b x)) (G z)).symm.trans (congrArg l he)

end BMSZ.Orbit.Eigenflag
