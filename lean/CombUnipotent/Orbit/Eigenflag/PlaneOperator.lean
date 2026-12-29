import CombUnipotent.Orbit.Eigenflag.GraphIncidence

/-! # A polynomial operator onto the positive plane off the central fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {s : ℂ}

/-- A polynomial operator with image in every incident plane and
with invertible restriction to the plane at nonzero parameter. -/
def plane_operator (Y : Module.End ℂ V) (s : ℂ) (n : ℕ) : Module.End ℂ V :=
  Y ^ n * (Y + s • 1)

omit [FiniteDimensional ℂ V] in
theorem incidence.shift_perp (hi : incidence C xs k T s P) (u : V) :
    (T + s • 1) u ∈ C.B.orthogonal P := by
  rw [BilinForm.mem_orthogonal_iff]
  intro v hv
  have he := hi.1 v u
  rw [hi.2.2.2.1 v hv,BilinForm.smul_left] at he
  rw [LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self,map_add,
    BilinForm.smul_right,add_comm]
  exact he

theorem incidence.end_middle (hi : incidence C xs k T s P) :
    (C.B.orthogonal P).map (T ^ xs.length) ≤ P := by
  have hm := hi.2.2.2.2 xs.length
  rw [ranks_end le_rfl,residualRank,modDim] at hm
  have h := Submodule.eq_of_le_of_finrank_le inf_le_left
    (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hm))
  exact inf_eq_left.mp h

theorem incidence.operator_mem (hi : incidence C xs k T s P) (u : V) :
    plane_operator T s xs.length u ∈ P :=
  hi.end_middle ⟨_,hi.shift_perp u,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem incidence.operator_eq (hi : incidence C xs k T s P)
    {v : V} (hv : v ∈ P) (n : ℕ) :
    plane_operator T s n v = (2*s^(n+1)) • v := by
  have h (j : ℕ) : (T^j) v = s^j • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,mul_apply_eq_comp,hi.2.2.2.1 v hv,map_smul,ih,smul_smul,pow_succ']
  rw [plane_operator,mul_apply_eq_comp,LinearMap.add_apply,LinearMap.smul_apply,
    one_apply_eq_self,hi.2.2.2.1 v hv,map_add,map_smul,h,smul_smul,pow_succ',
    two_mul,add_smul]

end BMSZ.Orbit.Eigenflag
