import CombUnipotent.CountingProof.StringParity

/-! # Type A block labels and ranks in Counting (6.14)–(6.19)

Here a bad row is counted once in the rank of the full bad block. Its
rank can be even well before a decomposition with duplicated rows exists.
We use the four type A labels of the group table in §2.3. -/

namespace BMSZ.TypeA
open Counting.Roots Orbit

/-- The quaternionic general linear label is available only in even rank. -/
inductive AdmissibleA (n : ℕ) : Family → Prop
  | real : AdmissibleA n .AR
  | quaternionic : n % 2 = 0 → AdmissibleA n .AH
  | linear : AdmissibleA n .A
  | cover : AdmissibleA n .cover

def unitaryLabel (cv : Bool) : Family := if cv then .cover else .A

theorem admissible_unitary (n : ℕ) (cv : Bool) : AdmissibleA n (unitaryLabel cv) := by
  cases cv
  · exact .linear
  · exact .cover

theorem unitary_parity (xs : DualPart) (cv : Bool) :
    goodBit xs.sum (unitaryLabel cv) = required cv xs := by
  cases cv <;> rfl

/-- The type A cases of (6.14). -/
def goodLabelA (n : ℕ) (f : Family) : Family :=
  if f = .cover ∧ n % 2 = 1 then .A else f

/-- The type A cases of (6.15). -/
def badLabelA (n : ℕ) (f : Family) : Family :=
  if f = .A ∧ n % 2 = 1 then .cover else f

def goodRankA (xs : DualPart) (f : Family) : ℕ :=
  (parityRows xs (goodBit xs.sum f)).sum

def badRankA (xs : DualPart) (f : Family) : ℕ :=
  (other xs (goodBit xs.sum f)).sum

variable {xs : DualPart} {f : Family}

theorem ranks_add (xs : DualPart) (f : Family) :
    goodRankA xs f + badRankA xs f = xs.sum := split_sum _ _

/-- Splitting the strings by parity controls the two ranks even before
imposing the relevance conditions of §6.3. -/
theorem rank_parities (xs : DualPart) (f : Family) :
    goodRankA xs f % 2 = (if goodBit xs.sum f = 0 then 0 else xs.sum % 2) ∧
      badRankA xs f % 2 = (if goodBit xs.sum f = 0 then xs.sum % 2 else 0) := by
  have ht := ranks_add xs f
  by_cases h : goodBit xs.sum f = 0
  · have he : goodRankA xs f % 2 = 0 :=
      even_total _ fun _ hk ↦ (mem_parityRows.mp hk).2.trans h
    simp only [ite_eq_left h]
    omega
  · have he : badRankA xs f % 2 = 0 := by
      apply even_total
      intro k hk
      have hn : k%2 ≠ goodBit xs.sum f := by simpa using (List.mem_filter.mp hk).2
      have := bit_lt xs.sum f
      omega
    simp only [ite_eq_right h]
    omega

/-- Equations (6.14)–(6.19) on the two ranks. In particular both general
linear quaternionic ranks are even. -/
theorem ranks_A (ha : AdmissibleA xs.sum f) :
    goodRankA xs f % 2 = (if f = .cover then 0 else xs.sum % 2) ∧
      badRankA xs f % 2 = (if f = .cover then xs.sum % 2 else 0) := by
  have h := rank_parities xs f
  rcases (show xs.sum % 2 = 0 ∨ xs.sum % 2 = 1 by omega) with he|he <;>
    cases ha <;> simp [goodBit, Nat.add_mod, he] at h ⊢ <;> omega

theorem blocks_admissible (ha : AdmissibleA xs.sum f) :
    AdmissibleA (goodRankA xs f) (goodLabelA xs.sum f) ∧
      AdmissibleA (badRankA xs f) (badLabelA xs.sum f) := by
  have hp := ranks_A ha
  cases ha with
  | real => exact ⟨.real,.real⟩
  | quaternionic hn =>
    simp [hn] at hp
    exact ⟨.quaternionic hp.1,.quaternionic hp.2⟩
  | linear =>
    by_cases ho : xs.sum % 2 = 1
    · exact ⟨.linear,by simp [badLabelA,ho]; exact .cover⟩
    · exact ⟨.linear,by simp [badLabelA,ho]; exact .linear⟩
  | cover =>
    by_cases ho : xs.sum % 2 = 1
    · exact ⟨by simp [goodLabelA,ho]; exact .linear,.cover⟩
    · exact ⟨by simp [goodLabelA,ho]; exact .cover,.cover⟩

/-- The good block always retains the prescribed bit. -/
theorem goodLabel_parity (ha : AdmissibleA xs.sum f) :
    goodBit (goodRankA xs f) (goodLabelA xs.sum f) = goodBit xs.sum f := by
  have hg := (ranks_A ha).1
  rcases (show xs.sum % 2 = 0 ∨ xs.sum % 2 = 1 by omega) with he|he <;>
    cases ha <;> simp [goodLabelA,goodBit,he] at hg ⊢ <;> omega

/-- Exactly when recomputing the prescribed bit in the bad block works.
For odd-rank real GL the bad block must keep its ambient designation. -/
theorem badLabel_parity_iff (ha : AdmissibleA xs.sum f) :
    goodBit (badRankA xs f) (badLabelA xs.sum f) = goodBit xs.sum f ↔
      f ≠ .AR ∨ xs.sum % 2 = 0 := by
  have hb := (ranks_A ha).2
  rcases (show xs.sum % 2 = 0 ∨ xs.sum % 2 = 1 by omega) with he|he <;>
    cases ha <;> simp [badLabelA,goodBit,he] at hb ⊢ <;> omega

theorem goodBlock_rows (ha : AdmissibleA xs.sum f) :
    ∀ k ∈ parityRows xs (goodBit xs.sum f),
      k % 2 = goodBit (goodRankA xs f) (goodLabelA xs.sum f) := by
  rw [goodLabel_parity ha]
  exact fun _ hk ↦ (mem_parityRows.mp hk).2

/-- The assertion about the rows after (6.15) also holds vacuously on
an empty bad block. This refines the bit-level criterion. -/
theorem badBlock_rows_iff (ha : AdmissibleA xs.sum f) :
    (∀ k ∈ other xs (goodBit xs.sum f),
      k % 2 ≠ goodBit (badRankA xs f) (badLabelA xs.sum f)) ↔
      f ≠ .AR ∨ xs.sum % 2 = 0 ∨ other xs (goodBit xs.sum f) = [] := by
  have hn (k) (hk : k ∈ other xs (goodBit xs.sum f)) : k%2 ≠ goodBit xs.sum f := by
    simpa using (List.mem_filter.mp hk).2
  by_cases he : f ≠ .AR ∨ xs.sum % 2 = 0
  · rw [(badLabel_parity_iff ha).mpr he]
    exact iff_of_true hn (by tauto)
  · have hne := mt (badLabel_parity_iff ha).mp he
    have := bit_lt xs.sum f
    have := bit_lt (badRankA xs f) (badLabelA xs.sum f)
    constructor
    · intro h
      right; right
      by_contra h₀
      obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ h₀
      have := h k hk
      have := hn k hk
      omega
    · intro h
      have hempty : other xs (goodBit xs.sum f) = [] := by tauto
      simp [hempty]

/-- In the unitary families, evenness of n_b is automatic for the linear
label. For the cover it is equivalent to even total rank. -/
theorem badSize_even_iff (xs : DualPart) (cv : Bool) :
    (other xs (required cv xs)).sum % 2 = 0 ↔ cv = false ∨ xs.sum % 2 = 0 := by
  have h := (ranks_A (xs := xs) (admissible_unitary xs.sum cv)).2
  rw [badRankA,unitary_parity] at h
  rw [h]
  cases cv <;> simp [unitaryLabel]

end BMSZ.TypeA
