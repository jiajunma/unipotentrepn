import CombUnipotent.Annihilator.VermaGenerator
import CombUnipotent.Annihilator.VermaEigen

/-! # Surviving generators and the weights of spanning words

The unproved ordinary Verma basis assertion is kept as an explicit
hypothesis. The weight calculation holds for any cyclic quotient.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem simple_quotient_of_basis (h : R.VermaPBW) (ν : B.Weight) :
    ∃ M : Fibre D.U, R.IsSimpleQuotient ν M := by
  obtain ⟨b, _⟩ := h ν _ _ (R.presented_kernel ν) (R.presented_cyclic ν)
  apply (R.simple_quotient_iff ν).mpr
  intro ht
  obtain ⟨u, hu⟩ := R.presented_cyclic ν (b 0)
  apply b.ne_zero 0
  rw [← hu]
  exact (show u ∈ PBW.relations (R.presented ν) (R.vector ν) by
    rw [R.presented_kernel, ht]; trivial)

theorem total_counts (l : List R.positive) :
    R.total (R.counts l) = (l.map Subtype.val).sum := by
  induction l with
  | nil => simp [total, counts]
  | cons a l ih => rw [R.total_cons, ih, List.map_cons, List.sum_cons, add_comm]

theorem shifted_word {δ : B.Weight} {M : Fibre D.U} {v : M.V}
    (h : R.relations (δ + R.rho) ≤ PBW.relations M v) (l : List R.positive) :
    M.d (word R.lower l) v ∈ B.spaceAt M (δ - (l.map Subtype.val).sum) := by
  simpa only [add_sub_cancel_right, R.total_counts] using R.weight_word h l

end BMSZ.Counting.Continuation.AV.Flag.Roots
