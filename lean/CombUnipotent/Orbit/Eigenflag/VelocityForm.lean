import CombUnipotent.Orbit.Eigenflag.Velocity

/-! # The derivative of the symmetric gap pairing -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
/-- Differentiate the lift pairing on an intermediate plane. -/
theorem velocity_pairing (hv : FlagVelocity C T D j P)
    {u z w : V} (hu : u ∈ P)
    (hw : w - D z ∈ C.B.orthogonal P) :
    C.B (D u) z + C.B u w = 0 := by
  have ha := BilinForm.mem_orthogonal_iff.mp hw u hu
  rw [map_sub,sub_eq_zero] at ha
  rw [ha]
  exact hv.skew u z

omit [FiniteDimensional ℂ V] in
/-- A generator is orthogonal to its first variation. The
symmetric pairing on the gap supplies the factor two. -/
theorem velocity_null (ht : T ∈ C.g) (hs : C.ε * (-1)^j = 1)
    (hv : FlagVelocity C T D j P) {u z w : V} (hu : u ∈ P)
    (hz : (T^j) z = u) (hw : (T^j) w = D u) (he : w - D z ∈ C.B.orthogonal P) :
    gap_form C T j z w = 0 := by
  have ha := velocity_pairing hv hu he
  rw [← hw] at ha
  have es : C.B ((T^j) w) z = C.B u w := by
    rw [← hz]
    exact gap_symm ht hs z w
  rw [es,← two_mul] at ha
  change C.B ((T^j) z) w = 0
  rw [hz]
  exact (mul_eq_zero.mp ha).resolve_left (by norm_num)

end BMSZ.Orbit.Eigenflag
