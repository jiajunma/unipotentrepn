import CombUnipotent.Orbit.Eigenflag.Gap

/-! # Ordinary uniqueness and the two-dimensional exceptions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- In every ordinary case the only flag is the intersection of
the kernel with the image. This includes the equality of the width
with the first source column. -/
theorem ordinary_flag (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (ht : T ∈ C.g) (hc : HasColumns T (induce o k xs))
    (ho : exceptional o k xs = false) :
    admissible C T xs k P ↔ P = level T 1 := by
  have hg := gap_pattern hp hk h₂ hc
  simp only [ho,Bool.false_eq_true,↓reduceIte] at hg
  have hP (Q : Submodule ℂ V) (h : PairSpace C T (position xs k) Q) (hd : finrank ℂ Q = k) :
      Q = level T 1 := by
    have ha : Q = level T (position xs k) :=
      Submodule.eq_of_le_of_finrank_eq h.upper (hd.trans hg.1.symm)
    have hb : level T (position xs k+1) = Q :=
      Submodule.eq_of_le_of_finrank_eq h.lower (hg.2.trans hd.symm)
    have hj := top_position hp.sorted hk h₂
    split at hj
    · rw [hj] at hb
      exact hb.symm
    · rwa [hj] at ha
  rw [single_pair_iff hp ht (top_columns hp hk h₂ hc)]
  constructor
  · exact fun h ↦ hP _ h.1 h.2
  · rintro rfl
    obtain ⟨Q,hQ,hd⟩ := pair_space hp ht (top_columns hp hk h₂ hc)
    exact hP Q hQ hd ▸ (show PairSpace C T (position xs k) Q ∧ finrank ℂ Q = k from ⟨hQ,hd⟩)

/-- In the exceptional cases the incidence consists of the
intermediate subspaces with the lift condition for the level form. -/
theorem exceptional_flag (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (ht : T ∈ C.g) (hc : HasColumns T (induce o k xs))
    (ho : exceptional o k xs = true) :
    let j := position xs k
    admissible C T xs k P ↔ PairSpace C T j P ∧
      finrank ℂ P = column T (j+1) + 1 := by
  have hg := gap_pattern hp hk h₂ hc
  simp only [ho,↓reduceIte] at hg
  dsimp only
  rw [single_pair_iff hp ht (top_columns hp hk h₂ hc),hg.2]

end BMSZ.Orbit.Eigenflag
