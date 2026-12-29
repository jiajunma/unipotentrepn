import CombUnipotent.Orbit.Eigenflag.TopMiddle

/-! # The exceptional gaps in the corrected complex columns -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- The two corrections in the complex induction table. For
orthogonal type the excess is positive odd, for symplectic type
the deficit is positive odd. -/
def exceptional (o : Bool) (k : ℕ) (xs : DualPart) : Bool :=
  if first xs ≤ k then o && (k - first xs) % 2 == 1
  else !o && (first xs - k) % 2 == 1

/-- There is a dimension-two gap precisely in the two corrected cases. -/
theorem gap_pattern (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (hc : HasColumns T (induce o k xs)) :
    let j := position xs k
    if exceptional o k xs then column T j = k+1 ∧ column T (j+1) + 1 = k
    else column T j = k ∧ column T (j+1) = k := by
  dsimp only
  rw [top_position hp.sorted hk h₂]
  simp only [← hc.height,induce,Triple.cols,collapsed,exceptional]
  split <;> split <;> simp <;> omega

/-- The form on the multiplicity plane in the gap is symmetric in
both exceptional cases. -/
theorem sign_at_gap (hs : xs.SortedGE) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : exceptional o k xs = true) :
    (if o then (1 : ℂ) else -1) * (-1) ^ position xs k = 1 := by
  rw [top_position hs hk h₂]
  unfold exceptional at he
  split at he <;> rename_i h <;> cases o <;> simp_all

end BMSZ.Orbit.Eigenflag
