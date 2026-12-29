import CombUnipotent.CountingProof.ClassicalLabels
import CombUnipotent.CountingProof.PaperOvercount

/-! # JEMS 2.27 stated on assignments to the boxes of the two diagrams -/

namespace BMSZ.Counting.Cells
open Analysis (Kind)
open DualPart Orbit
variable {xs : DualPart} {s : Kind} {z : Signs}

theorem paper_fixed (hg : OrbitInput xs (root s)) (z : Signs) :
    Nat.card (All xs s z) =
      (if s = .Cstar ∨ s = .Dstar then 1 else 2 ^ (primitivePairs xs (root s)).card)
        * Nat.card (Special xs s z) := by
  rw [← Nat.card_congr (allEquiv hg z), ← Nat.card_congr (specialEquiv hg z)]
  exact ClassicalLabels.fixed hg z

theorem paper_reduced (h : DualOrbit xs (root s)) (hg : OrbitInput xs (root s))
    (z : Signs) (i : Branch) :
    Nat.card (Indices h z i) = Nat.card (All xs s z) :=
  (Nat.card_congr (coherent h z i)).trans
    ((ClassicalLabels.reduced h hg z i).trans (Nat.card_congr (allEquiv hg z)))

/-- On good parity the only numerical comparison required to reach the
stated count is the comparison with the indices in Corollary 8.7. -/
theorem paper_count_iff (h : DualOrbit xs (root s)) (hg : OrbitInput xs (root s))
    (z : Signs) (i : Branch) (n : ℕ) :
    n = (if s = .Cstar ∨ s = .Dstar then 1 else 2 ^ (primitivePairs xs (root s)).card)
      * Nat.card (Special xs s z) ↔ n = Nat.card (Indices h z i) := by
  rw [paper_reduced h hg, paper_fixed hg]

def paperCountSpec {xs : DualPart} {s : Kind} (h : DualOrbit xs (root s))
    (_ : OrbitInput xs (root s)) (z : Signs) (i : Branch) (n : ℕ) : Prop :=
  n = (if s = .Cstar ∨ s = .Dstar then 1 else 2 ^ (primitivePairs xs (root s)).card)
    * Nat.card (Special xs s z) ↔ n = Nat.card (Indices h z i)

/-- Definition 8.5 concerns the bad part, which is empty here. -/
theorem good_unaffected (h : DualOrbit xs (root s)) (hg : OrbitInput xs (root s))
    (hz : Form xs s z) (i : Branch) :
    Nat.card (Unmatched h z i) = Nat.card (Indices h z i) := by
  have hb : bad xs s = [] := by
    have he : xs.filter (fun x ↦ !(x%2 == (oddRows (root s)).toNat)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro k hk
      simp [hg.row_mod k hk]
    rw [bad,glColumns,halfOther,he]
    rfl
  exact ((unaffected_iff h hz i).mpr (Or.inr (Or.inl hb))).trans
    ((count_spec h z i).trans (Nat.card_congr (coherent h z i).symm))

end BMSZ.Counting.Cells
