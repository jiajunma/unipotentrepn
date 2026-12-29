import CombUnipotent.Orbit.Eigenflag.InducedFibre

/-! # Realization and both exceptional examples -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- For each source partition the count occurs on an actual skew
endomorphism of any ambient classical space of the required size. -/
theorem realized (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (hd : finrank ℂ V = xs.sum + 2*k) :
    ∃ T ∈ C.g, HasColumns T (induce o k xs) ∧
      {P | admissible C T xs k P}.ncard = if exceptional o k xs then 2 else 1 := by
  obtain ⟨T,ht,hc⟩ := (induce_partition hk hp h₂).matrix he (by rw [induce_size o k xs hk,hd])
  exact ⟨T,ht,hc,top_flag_count hp hk h₂ he ht hc⟩

/-- A zero-dimensional source and a line give two flags in the
orthogonal plane, one in the symplectic plane. -/
theorem zero_middle (he : C.ε = if o then 1 else -1) (hd : finrank ℂ V = 2) :
    ∃ T ∈ C.g, HasColumns T (induce o 1 []) ∧
      {P | admissible C T [] 1 P}.ncard = if o then 2 else 1 := by
  have hp : Partition o [] := ⟨by simp [List.sortedGE_iff_pairwise],
    by cases o <;> simp [Parity,DualPart.PairParity]⟩
  have h := realized (k := 1) hp (by decide) (by decide) he hd
  cases o <;> exact h

/-- The negative odd symplectic gap already occurs in dimension
four, with two Jordan chains of length two. -/
theorem two_chains (he : C.ε = -1) (hd : finrank ℂ V = 4) :
    ∃ T ∈ C.g, HasColumns T (induce false 1 [2]) ∧
      {P | admissible C T [2] 1 P}.ncard = 2 := by
  have hp : Partition false [2] := ⟨by simp [List.sortedGE_iff_pairwise],
    by simp [Parity,DualPart.PairParity]⟩
  exact realized (k := 1) hp (by decide) (by decide) he hd

end BMSZ.Orbit.Eigenflag
