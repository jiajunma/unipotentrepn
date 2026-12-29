import CombUnipotent.Orbit.Eigenflag.PlaneSeparator
import CombUnipotent.Orbit.Eigenflag.TopFlags

/-! # The unique normalized tensor of a separated plane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {L : Fin k → Dual ℂ V} {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

variable {r s q : MvPolynomial τ ℂ}

variable {p q' : Brackets V k}

/-- Every separated plane has exactly one representative on
the normalized slice. -/
theorem separates_plane.unique_tensor (h : separates_plane P L) (hd : finrank ℂ P = k) :
    ∃! p : Brackets V k, plane_line P p ∧ p L = 1 := by
  obtain ⟨w,ht,hw⟩ := h.frame hd
  have hm (j : Fin k) : w j ∈ P := hw ▸ Submodule.subset_span (Set.mem_range_self j)
  have he : plucker w L = 1 := by
    rw [plucker_det,show (Matrix.of fun i j ↦ L i (w j)) = 1 from
      Matrix.ext fun i j ↦ (ht i j).trans Matrix.one_apply.symm,Matrix.det_one]
  refine ⟨plucker w,⟨⟨hd,w,1,hm,(one_smul _ _).symm⟩,he⟩,?_⟩
  intro p hp
  exact (hp.1.change ht hw).trans (by rw [hp.2,one_smul])

theorem plane_line.unique_normalized (hp : plane_line P p) (he : p L = 1)
    (hq : plane_line P q') (hf : q' L = 1) : p = q' := by
  have hn : p L ≠ 0 := he ▸ one_ne_zero
  have ht := normalized_test hn
  have hw := hp.recover hn
  exact (hp.change ht hw).trans ((by rw [he,hf] :
    p L • plucker (normalized_columns L p) = q' L • plucker (normalized_columns L p)).trans
      (hq.change ht hw).symm)

theorem plane_line.unique_plane {Q : Submodule ℂ V}
    (hp : plane_line P p) (hq : plane_line Q p) (he : p L = 1) :
    P = Q := by
  have hn : p L ≠ 0 := he ▸ one_ne_zero
  exact (hp.recover hn).symm.trans (hq.recover hn)

end BMSZ.Orbit.Eigenflag
