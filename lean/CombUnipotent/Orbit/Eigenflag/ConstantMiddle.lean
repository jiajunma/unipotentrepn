import CombUnipotent.Orbit.Eigenflag.Parameter

/-! # Constancy of the middle powers in the parameter direction -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

omit [FiniteDimensional ℂ V] in
theorem power_preserves_perp (ht : T ∈ C.g) (hk : P ≤ ker T)
    (i : ℕ) {u : V} (hu : u ∈ C.B.orthogonal P) : (T^i) u ∈ C.B.orthogonal P := by
  cases i with
  | zero => simpa
  | succ i =>
    rw [pow_succ',mul_apply_eq_comp]
    exact killed_perp ht hk _

omit [FiniteDimensional ℂ V] in
/-- Two first variations with the same middle action induce
the same first variation of every middle power. -/
theorem middle_power_eq (ht : T ∈ C.g) (hk : P ≤ ker T)
    (he : ∀ u ∈ C.B.orthogonal P, A u - F u ∈ P) (i : ℕ) :
    middle_map C P (power_variation T A i) = middle_map C P (power_variation T F i) := by
  ext u
  change P.mkQ (power_variation T A i u) = P.mkQ (power_variation T F i u)
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero P).mpr
  induction i with
  | zero => simp [power_variation]
  | succ i ih =>
    rw [power_variation,power_variation,LinearMap.add_apply,LinearMap.add_apply,
      mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
      add_sub_add_comm,← map_sub,mem_ker.mp (hk ih),add_zero]
    exact he _ (power_preserves_perp ht hk i u.prop)

omit [FiniteDimensional ℂ V] in
theorem middle_minors_eq (ht : T ∈ C.g) (hk : P ≤ ker T)
    (he : ∀ u ∈ C.B.orthogonal P, A u - F u ∈ P) :
    middle_minors C P T A ↔ middle_minors C P T F := by
  unfold middle_minors
  simp only [middle_power_eq ht hk he]

end BMSZ.Orbit.Eigenflag
