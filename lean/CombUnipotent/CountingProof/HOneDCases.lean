import CombUnipotent.CountingProof.HeckeInversion

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The two possible length signs. -/
theorem lengthSign_cases (z : W) : lengthSign cs z = 1 ∨ lengthSign cs z = -1 := by
  unfold lengthSign
  generalize cs.length z = n
  induction n with
  | zero =>
      exact Or.inl (pow_zero (-1 : Scalars))
  | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h
      · right
        rw [h, one_mul]
      · left
        rw [h, neg_mul, one_mul, neg_neg]

end BMSZ.Counting.Hecke
