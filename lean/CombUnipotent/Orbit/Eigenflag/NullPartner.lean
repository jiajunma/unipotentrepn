import CombUnipotent.Orbit.Eigenflag.LevelForm

/-! # Null generators and their complementary directions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- Every intermediate plane is generated over the next level by
one vector which lifts to a null vector of the level form. -/
theorem gap_generator (ht : T ∈ C.g) (h : PairSpace C T j P)
    (hd : finrank ℂ P = column T (j+1) + 1) :
    ∃ x : V, (T^j) x ∈ P ∧ (T^j) x ∉ level T (j+1) ∧
      gap_form C T j x x = 0 ∧ P = level T (j+1) ⊔ ℂ ∙ ((T^j) x) := by
  have hn : ¬ P ≤ level T (j+1) := by
    intro e
    have : finrank ℂ P ≤ column T (j+1) := Submodule.finrank_mono e
    omega
  obtain ⟨u,hu,hn⟩ := Set.not_subset.mp (show ¬ (P : Set V) ⊆ level T (j+1) from hn)
  obtain ⟨x,rfl⟩ := (h.upper hu).2
  refine ⟨x,hu,hn,gap_iso ht h hu hu,le_antisymm ?_ (sup_le h.lower
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)))⟩
  intro z hz
  obtain ⟨a,ha⟩ := reduce_line h.lower hd hu hn hz
  exact Submodule.mem_sup.mpr ⟨_,ha,_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
    sub_add_cancel _ _⟩

/-- A null vector outside the radical has a complementary null vector
with nonzero pairing. The same formula works for either gap. -/
theorem null_partner (ht : T ∈ C.g) (hs : C.ε * (-1)^j = 1) {x : V}
    (hx : (T^j) x ∈ level T j) (hn : (T^j) x ∉ level T (j+1))
    (hx₀ : gap_form C T j x x = 0) :
    ∃ y : V, (T^j) y ∈ level T j ∧ gap_form C T j x y ≠ 0 ∧
      gap_form C T j y y = 0 := by
  have h := mt (gap_radical ht hx).mp hn
  push Not at h
  obtain ⟨z,hz,hxz⟩ := h
  let a := gap_form C T j z z / (2 * gap_form C T j x z)
  refine ⟨z - a • x,?_,?_,?_⟩
  · rw [map_sub,map_smul]
    exact Submodule.sub_mem _ hz (Submodule.smul_mem _ _ hx)
  · simpa only [map_sub,map_smul,hx₀,smul_zero,sub_zero] using hxz
  · simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hx₀,
      gap_symm ht hs x z]
    dsimp only [a]
    field_simp
    ring

end BMSZ.Orbit.Eigenflag
