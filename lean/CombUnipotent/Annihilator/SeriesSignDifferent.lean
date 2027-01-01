import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Distinct sign assignments have a distinguishing coordinate. -/
theorem cube_different (A B : Finset ι) (hne : A ≠ B) :
    (∃ i, i ∈ A ∧ i ∉ B) ∨ ∃ i, i ∈ B ∧ i ∉ A := by
  by_contra h
  apply hne
  apply Finset.ext
  intro i
  constructor
  · intro hi
    by_contra hib
    exact h (Or.inl ⟨i, hi, hib⟩)
  · intro hi
    by_contra hia
    exact h (Or.inr ⟨i, hi, hia⟩)

end BMSZ.Counting.Continuation.AV.Packet
