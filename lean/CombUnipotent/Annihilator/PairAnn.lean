import CombUnipotent.Annihilator.RealBasis

/-! # Annihilator statements about zero and simple classes only -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module
open scoped Classical

variable {R J : Type} [Ring R] [Algebra ℂ R]

/-- Read Ann from a zero or simple class, including the convention Ann(0) = U.
No value is assigned to arbitrary virtual combinations or to extensions. -/
def PairAnn (M : J → Fibre R) (x : KGroup J) (L : TwoSidedIdeal R) : Prop :=
  (x = 0 ∧ ⊤ = L) ∨ ∃ i, x = irrBasis J i ∧ (M i).ann = L

namespace PairAnn
variable {M : J → Fibre R} {L : TwoSidedIdeal R}

theorem zero : PairAnn M 0 L ↔ ⊤ = L := by
  refine ⟨?_,fun h ↦ Or.inl ⟨rfl,h⟩⟩
  rintro (h|⟨i,hi,_⟩)
  · exact h.2
  exact ((irrBasis J).ne_zero i hi.symm).elim

theorem simple (i : J) : PairAnn M (irrBasis J i) L ↔ (M i).ann = L := by
  refine ⟨?_,fun h ↦ Or.inr ⟨i,rfl,h⟩⟩
  rintro (h|⟨j,he,hj⟩)
  · exact ((irrBasis J).ne_zero i h.1).elim
  exact (irrBasis J).injective he ▸ hj

end PairAnn
end BMSZ.Counting.Continuation.AV
