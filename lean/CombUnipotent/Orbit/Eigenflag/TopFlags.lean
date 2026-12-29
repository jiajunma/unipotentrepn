import CombUnipotent.Orbit.Eigenflag.GapPlanes

/-! # The actual flags and their cardinality over the induced orbit -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- The actual planes over a top matrix with the corrected columns
of (9.35), including all boundary middle strata in the test.
The repeated plane denotes the ordinary singleton fibre. -/
theorem top_flags (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) :
    ∃ P Q, (P ≠ Q ↔ exceptional o k xs = true) ∧
      ∀ R, admissible C T xs k R ↔ R = P ∨ R = Q := by
  cases ho : exceptional o k xs with
  | false =>
    refine ⟨level T 1,level T 1,by simp,fun R ↦ ?_⟩
    rw [ordinary_flag hp hk h₂ ht hc ho,or_self]
  | true =>
    have hg := gap_pattern hp hk h₂ hc
    simp only [ho,↓reduceIte] at hg
    have hs := sign_at_gap hp.sorted hk h₂ ho
    rw [← he] at hs
    obtain ⟨P,Q,_,_,hne,_,_,_,cover⟩ := gap_planes ht hs (by omega)
    exact ⟨P,Q,by simp [hne],fun R ↦ (exceptional_flag hp hk h₂ ht hc ho).trans (cover R)⟩

/-- Number of complex flags in the central fibre. The assertion
counts points. Scheme multiplicity requires the additional local
calculation of the projection. -/
theorem top_flag_count (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) :
    {P | admissible C T xs k P}.ncard = if exceptional o k xs then 2 else 1 := by
  obtain ⟨P,Q,hne,h⟩ := top_flags hp hk h₂ he ht hc
  have eq : {R | admissible C T xs k R} = ({P,Q} : Set (Submodule ℂ V)) := by
    ext R
    simp only [Set.mem_ofPred_eq,h,Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [eq]
  split
  · rename_i h₁
    exact Set.ncard_pair (hne.mpr h₁)
  · rename_i h₀
    have : P = Q := not_ne_iff.mp (mt hne.mp h₀)
    simp [this]

end BMSZ.Orbit.Eigenflag
