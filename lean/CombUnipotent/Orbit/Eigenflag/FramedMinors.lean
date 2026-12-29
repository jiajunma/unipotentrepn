import CombUnipotent.Orbit.Eigenflag.IncidenceVelocity

/-! # First-order middle powers in two independent frames -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {w : P →ₗ[ℂ] V ⧸ P}

omit [FiniteDimensional ℂ V] in
theorem shifted_power (T A D : Module.End ℂ V) (i : ℕ) :
    power_variation T (A - ⁅D,T⁆) i =
      power_variation T A i - (D*T^i - T^i*D) := by
  rw [Ring.lie_def,← commutator_power]
  induction i with
  | zero => simp [power_variation]
  | succ i ih =>
    rw [power_variation,ih,sub_mul,mul_sub,sub_add_sub_comm,power_variation,power_variation]

/-- The rank equations in arbitrary frames depend only on the
two first variations on the plane and its perpendicular. -/
theorem framed_minors {G : Module.End ℂ V} (hd : D ∈ C.g)
    (hf : ∀ u ∈ P, D u = F u)
    (hg : ∀ u ∈ P, ∀ z ∈ C.B.orthogonal P, C.B (F u) z + C.B u (G z) = 0)
    (i : ℕ) :
    minor_equations (middle_map C P (T^i))
      (middle_map C P (power_variation T A i + T^i*G - F*T^i)) (residualRank C T P i) ↔
    minor_equations (middle_map C P (T^i))
      (middle_map C P (power_variation T (A - ⁅D,T⁆) i)) (residualRank C T P i) := by
  rw [← middle_rank,minor_equations_iff,minor_equations_iff,shifted_power]
  refine forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_
  have hu : (T^i) z ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hz
  have hw : G z - D z ∈ C.B.orthogonal P := by
    rw [BilinForm.mem_orthogonal_iff]
    intro u h
    have eq := hd u z
    rw [hf _ h] at eq
    rw [map_sub]
    linear_combination hg u h z z.prop - eq
  let W := range (middle_map C P (T^i))
  have hj : P.mkQ ((T^i) (G z - D z)) ∈ W := ⟨⟨_,hw⟩,rfl⟩
  change P.mkQ (power_variation T A i z + (T^i) (G z) - F ((T^i) z)) ∈ W ↔
    P.mkQ (power_variation T A i z - (D ((T^i) z) - (T^i) (D z))) ∈ W
  rw [hf _ hu,show power_variation T A i z + (T^i) (G z) - F ((T^i) z) =
    power_variation T A i z - (F ((T^i) z) - (T^i) (D z)) + (T^i) (G z - D z)
    by rw [map_sub]; abel,map_add]
  exact W.add_mem_iff_left hj

end BMSZ.Orbit.Eigenflag
