import CombUnipotent.Orbit.Eigenflag.PlaneKernel

/-! # Exhausting the two null directions in a symmetric gap -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- The null cone of the dimension-two gap is the union of the
two null lines, pulled back to the whole level. -/
theorem null_alternatives (ht : T ∈ C.g) (hs : C.ε * (-1)^j = 1)
    {Q : Submodule ℂ V} (h : PairSpace C T j P) (g : PairSpace C T j Q)
    (hP : column T j = finrank ℂ P + 1) (hQ : column T j = finrank ℂ Q + 1)
    {x y z : V} (hx : (T^j) x ∈ P) (hy : (T^j) y ∈ Q)
    (hne : gap_form C T j x y ≠ 0)
    (hz : (T^j) z ∈ level T j) (hz₀ : gap_form C T j z z = 0) :
    (T^j) z ∈ P ∨ (T^j) z ∈ Q := by
  have en : (T^j) y ∉ P := fun h' ↦ hne (gap_iso ht h hx h')
  obtain ⟨a,ha⟩ := reduce_line h.upper hP (g.upper hy) en hz
  by_cases h₀ : a = 0
  · left
    simpa only [h₀,zero_smul,sub_zero] using ha
  have hp : (T^j) (z - a • y) ∈ P := by rw [map_sub,map_smul]; exact ha
  have e := gap_iso ht h hp hp
  have hy₀ := gap_iso ht g hy hy
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hz₀,hy₀,gap_symm ht hs y z] at e
  right
  rw [plane_kernel ht g hQ hy (h.upper hx) (by rwa [gap_symm ht hs x y]) hz]
  apply mul_left_cancel₀ h₀
  linear_combination -e/2

/-- Containing a generator of another intermediate plane forces
equality, since both contain the lower level. -/
theorem plane_eq {Q : Submodule ℂ V} (h : PairSpace C T j P)
    (hd : finrank ℂ P = column T (j+1) + 1)
    (he : finrank ℂ Q = column T (j+1) + 1)
    {x : V} (hx : Q = level T (j+1) ⊔ ℂ ∙ ((T^j) x)) (hm : (T^j) x ∈ P) : Q = P := by
  apply Submodule.eq_of_le_of_finrank_eq _ (he.trans hd.symm)
  rw [hx]
  exact sup_le h.lower (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm))

end BMSZ.Orbit.Eigenflag
