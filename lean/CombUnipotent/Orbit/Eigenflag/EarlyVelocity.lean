import CombUnipotent.Orbit.Eigenflag.VariationForm

/-! # Recovering the ambient rank conditions through the insertion position -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- Rank equations for the moving middle of a fixed plane,
written at the ranks of the special fibre. -/
def middle_minors (C : ClassicalSpace V) (P : Submodule ℂ V) (T A : Module.End ℂ V) : Prop :=
  ∀ i, minor_equations (middle_map C P (T^i))
    (middle_map C P (power_variation T A i)) (residualRank C T P i)

theorem middle_minors_iff :
    middle_minors C P T A ↔ ∀ i, ∀ u ∈ C.B.orthogonal P, (T^i) u ∈ P →
      power_variation T A i u ∈ (C.B.orthogonal P).map (T^i) ⊔ P := by
  unfold middle_minors
  refine forall_congr' fun i ↦ ?_
  rw [← middle_rank,minor_equations_iff]
  constructor
  · intro h u hu he
    rw [← in_middle]
    exact h ⟨u,hu⟩ ((Submodule.Quotient.mk_eq_zero P).mpr he)
  · intro h u he
    exact in_middle.mpr (h u u.prop ((Submodule.Quotient.mk_eq_zero P).mp he))

omit [FiniteDimensional ℂ V] in
/-- At any power through the cut, a vector whose image is
in the plane is automatically perpendicular to it. -/
theorem through_cut (ht : T ∈ C.g) (h : PairSpace C T j P)
    (hi : i ≤ j) {u : V} (hu : (T^i) u ∈ P) : u ∈ C.B.orthogonal P := by
  rw [BilinForm.mem_orthogonal_iff]
  intro v hv
  obtain ⟨z,hz,rfl⟩ := h.lift_le ht hi hv
  rw [skew_pow ht]
  have he : C.B z ((T^i) u) = 0 := reflexive C _ _ (hz _ hu)
  rw [he,mul_zero]

theorem early_velocity (ht : T ∈ C.g) (h : PairSpace C T j P)
    (hm : middle_minors C P T A) (hi : i ≤ j) {u : V} (hu : (T^i) u ∈ P) :
    power_variation T A i u ∈ range (T^i) := by
  have hv := middle_minors_iff.mp hm i u (through_cut ht h hi hu) hu
  rw [sup_eq_left.mpr (h.lift_le ht hi)] at hv
  exact map_le_range hv

theorem on_plane_velocity (ht : T ∈ C.g) (h : PairSpace C T j P)
    (ha : P ≤ ker A) (hm : middle_minors C P T A)
    {u : V} (hu : (T^j) u ∈ P) : power_variation T A (j+1) u ∈ range (T^(j+1)) := by
  obtain ⟨v,hv⟩ := early_velocity ht h hm le_rfl hu
  refine ⟨v,?_⟩
  rw [power_variation,LinearMap.add_apply,pow_succ',mul_apply_eq_comp,
    mul_apply_eq_comp,mul_apply_eq_comp,hv,mem_ker.mp (ha hu),zero_add]

end BMSZ.Orbit.Eigenflag
