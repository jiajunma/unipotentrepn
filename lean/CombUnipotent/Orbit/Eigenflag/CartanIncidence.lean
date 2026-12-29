import CombUnipotent.Orbit.Eigenflag.NegateIncidence
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.CartanFrame

/-! # Cartan transport of the incidence at the opposite eigenplane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

omit [FiniteDimensional ℂ V] in
theorem cartan_isometry (C : ClassicalSpace V) :
    ∃ e : V ≃ₗ[ℂ] V, e.toLinearMap = C.L ∧ e ∈ C.isometryGroup ∧
      ∀ Y, e.conj Y = C.theta Y := by
  let e : V ≃ₗ[ℂ] V :=
    { C.L with
      toFun := C.L
      invFun := fun x ↦ C.d • C.L x
      left_inv := fun x ↦ by
        change C.d • C.L (C.L x) = x
        rw [C.L_sq,smul_smul,C.d_sq,one_smul]
      right_inv := fun x ↦ by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul] }
  refine ⟨e,rfl,C.B_L,fun Y ↦ LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective x
  change e (Y (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  exact (C.theta_L Y x).symm

theorem incidence.cartan (h : incidence C xs k T s P) :
    incidence C xs k (C.theta T) s (P.map C.L) := by
  obtain ⟨e,he,hi,hc⟩ := cartan_isometry C
  rw [← hc,← he]
  exact h.transport hi

/-- On the punctured locus the new incident plane is the
Cartan image of the opposite eigenspace. -/
theorem incidence.minus_cartan (h : incidence C xs k T s P) (hs : s ≠ 0) :
    incidence C xs k (-C.theta T) s ((Module.End.eigenspace T (-s)).map C.L) := by
  obtain ⟨Q,hQ⟩ := h.negate
  have he : Q = Module.End.eigenspace T (-s) := by
    rw [← hQ.eigenspace_eq hs]
    ext x
    rw [Module.End.mem_eigenspace_iff,Module.End.mem_eigenspace_iff,
      LinearMap.neg_apply,neg_eq_iff_eq_neg,neg_smul]
  rw [← he,← map_neg]
  exact hQ.cartan

end BMSZ.Orbit.Eigenflag
