import CombUnipotent.Orbit.Eigenflag.BoundaryRank

/-! # The collapse and three-column bounds over the whole special image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- The collapse upper bound uses only the ambient size, admissibility
of the source partition and inequalities on the middle. The argument
does not require a lower bound on the inserted column. -/
theorem admissible.collapse_rank (h : admissible C T xs k P)
    (ht : T ∈ C.g) (he : C.ε = if o then 1 else -1) (hp : Partition o xs)
    (hd : finrank ℂ V = xs.sum + 2*k) (i : ℕ) :
    powerRank T i ≤ ranks (glInduce o xs [k]) i := by
  have hc := nilpotent_columns (h.nilpotent ht hp.sorted)
  have hm := glInduce_spec hp [k]
  have hl : _ = (glRaw xs [k]).sum :=
    hc.size.trans (by rw [glRaw_sum,List.sum_singleton]; exact hd)
  have hu := hm.greatest _ (hc.partition ht he) hl ((dominates_iff_ranks hl.symm).mpr (by
    intro j
    rw [← hc j]
    exact h.raw_rank ht hp.sorted j))
  rw [hc i]
  exact (dominates_iff_ranks (hm.size.trans hl.symm)).mp hu i

theorem admissible.induced_rank (h : admissible C T xs k P) (ht : T ∈ C.g)
    (he : C.ε = if o then 1 else -1) (hp : Partition o xs)
    (hd : finrank ℂ V = xs.sum + 2*k) (hk : 0 < k) (h₂ : second xs ≤ k) (i : ℕ) :
    powerRank T i ≤ ranks (induce o k xs) i :=
  (h.collapse_rank ht he hp hd i).trans_eq (diagram_ranks (glInduce_zero hp hk h₂) i)

end BMSZ.Orbit.Eigenflag
