import CombUnipotent.Orbit.Eigenflag.Ordinary

/-! # The level form and its radical over a complex skew matrix -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- The form on lifts of the level. On the kernel of the next power
its radical is exactly the inverse image of the next level. -/
def gap_form (C : ClassicalSpace V) (T : Module.End ℂ V) (j : ℕ) :
    LinearMap.BilinForm ℂ V := LinearMap.comp C.B (T^j)

omit [FiniteDimensional ℂ V] in
theorem gap_symm (ht : T ∈ C.g) (hs : C.ε * (-1)^j = 1) (x y : V) :
    gap_form C T j y x = gap_form C T j x y := by
  change C.B ((T^j) y) x = C.B ((T^j) x) y
  rw [skew_pow ht j y,C.B_swap ((T^j) x) y,← mul_assoc,mul_comm _ C.ε,hs,one_mul]

omit [FiniteDimensional ℂ V] in
theorem gap_iso (ht : T ∈ C.g) (h : PairSpace C T j P)
    {x y : V} (hx : (T^j) x ∈ P) (hy : (T^j) y ∈ P) : gap_form C T j x y = 0 := by
  obtain ⟨z,hz,e⟩ := h.lift hy
  change C.B ((T^j) x) y = 0
  rw [skew_pow ht,← e,← skew_pow ht]
  exact hz _ hx

theorem gap_radical (ht : T ∈ C.g) {x : V} (hx : (T^j) x ∈ level T j) :
    (∀ y, (T^j) y ∈ level T j → gap_form C T j x y = 0) ↔
      (T^j) x ∈ level T (j+1) := by
  constructor
  · intro h
    refine ⟨hx.1,?_⟩
    rw [← orthogonal_ker_pow ht]
    exact fun y hy ↦ reflexive C _ _ (h _ (mem_prelevel.mpr hy))
  · intro h y hy
    have hh := h.2
    rw [← orthogonal_ker_pow ht] at hh
    exact reflexive C _ _ (hh _ (mem_prelevel.mp hy))

end BMSZ.Orbit.Eigenflag
