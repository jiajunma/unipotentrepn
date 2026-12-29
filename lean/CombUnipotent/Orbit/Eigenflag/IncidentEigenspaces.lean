import CombUnipotent.Orbit.Eigenflag.PlaneOperator
import CombUnipotent.Orbit.Eigenflag.NegativeImage

/-! # The two nonzero eigenspaces throughout the incidence -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

/-- Every eigenvector for a nonzero parameter lies in the
incident plane even if the middle is on its boundary. -/
theorem incidence.eigenspace_eq (h : incidence C xs k T s P) (hs : s ≠ 0) :
    Module.End.eigenspace T s = P := by
  refine le_antisymm ?_ (fun x hx ↦ Module.End.mem_eigenspace_iff.mpr (h.2.2.2.1 x hx))
  intro x hx
  have he := Module.End.mem_eigenspace_iff.mp hx
  have hp := h.operator_mem x
  have hh (n : ℕ) : (T^n) x = s^n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,mul_apply_eq_comp,he,map_smul,ih,smul_smul,pow_succ']
  rw [plane_operator,mul_apply_eq_comp,LinearMap.add_apply,he,LinearMap.smul_apply,
    one_apply_eq_self,← add_smul,map_smul,hh,smul_smul,← two_mul] at hp
  exact (P.smul_mem_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs) (pow_ne_zero _ hs))).mp hp

/-- Orthogonal complement of the positive plane is exactly
the image of the opposite shift. -/
theorem incidence.shift_range (h : incidence C xs k T s P) (hs : s ≠ 0) :
    range (T + s • 1) = C.B.orthogonal P := by
  have he : C.B.orthogonal (range (T + s • 1)) = P := by
    rw [← h.eigenspace_eq hs]
    ext u
    rw [BilinForm.mem_orthogonal_iff,Module.End.mem_eigenspace_iff]
    have e (v : V) : C.B ((T + s • 1) v) u = C.B v (s • u - T u) := by
      rw [LinearMap.add_apply,BilinForm.add_left,eq_neg_of_add_eq_zero_left (h.1 v u),
        LinearMap.smul_apply,one_apply_eq_self,BilinForm.smul_left,map_sub,
        BilinForm.smul_right,neg_add_eq_sub]
    constructor
    · intro hx
      refine (sub_eq_zero.mp (C.nondegenerate.2 _ ?_)).symm
      exact fun v ↦ (e v).symm.trans (hx _ ⟨v,rfl⟩)
    · rintro hx _ ⟨v,rfl⟩
      rw [e,hx,sub_self,map_zero]
  rw [← he,BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)]

theorem incidence.negative_dimension (h : incidence C xs k T s P) (hs : s ≠ 0) :
    finrank ℂ (ker (T + s • 1)) = k := by
  have hr := (T + s • 1).finrank_range_add_finrank_ker
  rw [h.shift_range hs,add_comm] at hr
  exact (Nat.add_right_cancel (hr.trans (C.dim_perp P).symm)).trans h.2.2.1

end BMSZ.Orbit.Eigenflag
