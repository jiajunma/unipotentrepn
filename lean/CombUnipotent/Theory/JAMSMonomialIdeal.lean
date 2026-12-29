import CombUnipotent.Theory.JAMSMonomialVerma

/-! # A proper cyclic annihilator containing the shifted minors -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

/-- Use the cyclic submodule of the initial vector to fix the character. -/
def initialIdeal (m : ℕ) : TwoSidedIdeal (Family.linear.U (m + 1)) :=
  let d := monomialAction (m + 1)
  let v := initialVector m
  TwoSidedIdeal.mk' {u | ∀ a, d u (d a v) = 0}
    (by intro a; rw [map_zero]; rfl)
    (by
      intro x y hx hy a
      rw [map_add, LinearMap.add_apply, hx a, hy a, add_zero])
    (by
      intro x hx a
      rw [map_neg, LinearMap.neg_apply, hx a, neg_zero])
    (by
      intro x y hy a
      rw [map_mul, Module.End.mul_apply, hy a, map_zero])
    (by
      intro x y hx a
      rw [map_mul, Module.End.mul_apply]
      simpa only [map_mul, Module.End.mul_apply] using hx (y * a))

theorem mem_initial_ideal {m : ℕ} {u : Family.linear.U (m + 1)} :
    u ∈ initialIdeal m ↔ ∀ a, monomialAction (m + 1) u
      (monomialAction (m + 1) a (initialVector m)) = 0 := by
  simp only [initialIdeal, TwoSidedIdeal.mem_mk', Set.mem_setOf_eq]

theorem initial_proper (m : ℕ) : initialIdeal m ≠ ⊤ := by
  intro h
  have he := mem_initial_ideal.mp ((initialIdeal m).one_mem_iff.mpr h) 1
  exact cyclic_unit_nonzero (monomialAction (m + 1)) (initialVector m) (initial_nonzero m) he

theorem minor_mem_initial {m : ℕ} (i j k l : Fin (m + 1)) :
    minorRelation i j k l ∈ initialIdeal m := by
  refine mem_initial_ideal.mpr fun a ↦ ?_
  rw [relation_zero]
  rfl

end BMSZ.Theory.Paper.JAMS.Minimal
