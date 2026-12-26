import CombUnipotent.JInduction.Joined

/-! # Recovering the leading multiplicity by positivity and column tests -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open DualPart Orbit Symbols

variable {P Q R : YoungDiagram} {p q : Weyl.Pair} {n h : ℕ}
open Roots

/-- Extraction from an upper triangular matrix with nonnegative entries.
The row indexed by i gives the answer as soon as all higher tests vanish. -/
theorem extract {ι : Type} [Fintype ι] (d x t : ι → ℕ) (A : ι → ι → ℕ)
    (hex : ∀ i, t i = ∑ j, x j * A i j)
    (hd : ∀ i, A i i = 1) (hu : ∀ i j, A i j ≠ 0 → i ≠ j → d i < d j)
    (i : ι) (hz : ∀ j, d i < d j → t j = 0) :
    x i = t i := by
  have hle (j : ι) : x j ≤ t j := by
    rw [hex j]
    simpa only [hd, mul_one] using
      single_le_sum (f := fun k ↦ x k * A j k) (fun k _ ↦ Nat.zero_le _) (mem_univ j)
  rw [hex i, sum_eq_single_of_mem i (mem_univ i), hd, mul_one]
  intro j _ hj
  by_cases h : A i j = 0
  · rw [h, mul_zero]
  have he := (hle j).trans_eq (hz j (hu i j h (Ne.symm hj)))
  rw [Nat.eq_zero_of_le_zero he, zero_mul]

abbrev Indices (I : Type) [Fintype I] := Wreath.Index (Fintype.card I)

def matrix {n : ℕ} (i j : Wreath.Index n) := test (source (pair i)) (pair j)

theorem matrix_diag (i : Wreath.Index n) : matrix i i = 1 := (built (pair i)).peak.one

theorem matrix_up (i j : Wreath.Index n) (h : matrix i j ≠ 0) (hne : i ≠ j) :
    b (pair i) < b (pair j) := by
  have hl := (built (pair i)).peak.lower (q := pair j) h
  exact lt_of_not_ge fun hr ↦ hne (pair_injective (hl.2 hr).symm)

variable {I J : Type} [Fintype I] [Fintype J]

def letters (I : Type) [Fintype I] (i : Indices I) : (source (pair i)).K ≃ I :=
  Fintype.equivOfCardEq ((built (pair i)).peak.rank.symm.trans (pair_rank i))

abbrev two (i : Wreath.Index n × Wreath.Index h) := joinRows (pair i.1) (pair i.2)

def kronecker (i j : Wreath.Index n × Wreath.Index h) :=
  matrix i.1 j.1 * matrix i.2 j.2

theorem kronecker_diag (i : Wreath.Index n × Wreath.Index h) : kronecker i i = 1 := by
  rw [kronecker, matrix_diag, matrix_diag, one_mul]

theorem kronecker_up (i j : Wreath.Index n × Wreath.Index h)
    (hij : kronecker i j ≠ 0) (hne : i ≠ j) : b (two i) < b (two j) := by
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hij
  simp only [two, b_join]
  by_cases he : i.1 = j.1
  · rw [he]
    exact Nat.add_lt_add_left (matrix_up _ _ hr (fun hf ↦ hne (Prod.ext he hf))) _
  · have ht := (built (pair i.2)).peak.lower (q := pair j.2) hr
    exact Nat.add_lt_add_of_lt_of_le (matrix_up _ _ hl he) ht.1

def both (i : Wreath.Index n × Wreath.Index h) :=
  together (source (pair i.1)) (source (pair i.2))

theorem both_peak (i : Wreath.Index n × Wreath.Index h) : Peak (both i) (two i) :=
  (built _).peak.together_right (built _)

variable {a c : ℕ} (e : Fin a ⊕ Fin c ≃ I ⊕ J)
  (u : Nat.Partition a) (v : Nat.Partition c)

abbrev target (u : Nat.Partition a) (v : Nat.Partition c) :=
  (partitionDiagram u, partitionDiagram v)

def restricted (i : Indices I × Indices J) :=
  ((signed I).tensor (signed J)).mult ((label e u v).comp blocks) i

theorem restricted_eq (i : Indices I × Indices J) :
    test (both i) (target u v) = ∑ j, restricted e u v j * kronecker i j := by
  let d := letters I i.1
  let f := letters J i.2
  rw [Fintype.sum_prod_type, both, reletter_both _ _ d f,
    product_test (reletter _ d) (reletter _ f) e u v]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [← reletter_test, ← reletter_test]
  rfl

theorem leading (i : Indices I × Indices J) (hd : b (target u v) ≤ b (two i)) :
    restricted e u v i = if target u v = two i then 1 else 0 := by
  refine Eq.trans (extract (fun j ↦ b (two j)) _ _ _ (restricted_eq e u v)
    kronecker_diag kronecker_up i ?_) (both_peak i _ hd)
  intro j hj
  have hl := hd.trans_lt hj
  exact (both_peak j _ hl.le).trans (ite_eq_right fun he ↦ hl.ne (congrArg b he))

end BMSZ.Counting.JInduction
