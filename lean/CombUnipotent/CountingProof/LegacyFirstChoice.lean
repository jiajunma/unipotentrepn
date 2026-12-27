import CombUnipotent.CountingProof.LegacySignature
import CombUnipotent.CountingProof.Standalone
import CombUnipotent.CountingProof.CMPrimitive

/-!
# First-pair factor in countC and countM of combunipotent/recursive.py

Here C and M are the two ordinary targets of Proposition 10.12.
The D and B values called by the original code refer to one selection.
-/

namespace BMSZ.Counting.Legacy
open DualPart SignatureCounts Orbit

variable {xs : DualPart} {b : Bool} {w : PPSet}

/-- The branch in lines 127--134 and 213--220. -/
def read (strict : Bool) (f : TailClass → ℕ) : ℕ :=
  if strict then 2 * total f else f .DD + f .RC

def countCM (b : Bool) : DualPart → ℕ
  | [] => if b then 1 else 0
  | [x] => if b then read (decide (x > 0)) (countBD true 1 1 []) else 1
  | x :: y :: rest => read (decide (x > y)) (countBD b 1 1 (y :: rest))

theorem read_eq (d : Bool) (f : SignatureCounts.Triple) :
    read d (atWeights 1 1 f) = (if d then 2 else 1) * readCM d f := by
  cases d
  · simp [read, atWeights, Triple.get, readCM, evaluate_append]
  · simp only [read, readCM, ↓reduceIte, total_atWeights]

/-- A primitive first pair is the only choice already included. -/
def firstChoice (xs : DualPart) (b : Bool) : ℕ :=
  if 0 ∈ primitivePairs xs (cmLabel b) then 2 else 1

theorem countCM_spec (h : OrbitInput xs (cmLabel b)) :
    countCM b xs = firstChoice xs b * countsCM b xs := by
  cases xs with
  | nil => cases b <;> simp [countCM, firstChoice, primitivePairs, h.regular, countsCM]
  | cons x rest =>
    rw [firstChoice, if_congr (cm_primitive_iff h) rfl rfl]
    cases rest with
    | nil =>
      have hx := h.head_pos
      cases b
      · simp [countCM, countsCM, readCM, recurse, evaluate]
      · simp [countCM, countsCM, first, hx, countBD_eq, read_eq]
    | cons y ys =>
      simp [countCM, countsCM, first, countBD_eq, read_eq]

theorem countCM_standalone (h : OrbitInput xs (cmLabel b)) :
    countCM b xs = firstChoice xs b * countPBP xs (cmLabel b) := by
  rw [countCM_spec h]
  cases b
  · rw [countsCM_C]; rfl
  · rw [countsCM_M h.positive]; rfl

theorem countCM_selection (h : OrbitInput xs (cmLabel b))
    (hw : w ∈ selections xs (cmLabel b)) :
    countCM b xs = firstChoice xs b * (atSelection xs (cmLabel b) w).length := by
  rw [countPBP_exact h hw, countCM_standalone h]

theorem one_selection_pos (h : OrbitInput xs (cmLabel b)) : 0 < countPBP xs (cmLabel b) := by
  cases xs with
  | nil =>
    cases b
    · have := h.length_C rfl
      contradiction
    · exact Nat.zero_lt_one
  | cons x rest =>
    rw [← countPBP_special h]
    exact prop_10_12_positive h (Finset.mem_powerset.mpr (Finset.empty_subset _))

theorem countCM_pos (h : OrbitInput xs (cmLabel b)) : 0 < countCM b xs := by
  rw [countCM_standalone h]
  exact Nat.mul_pos (by unfold firstChoice; split <;> decide) (one_selection_pos h)

theorem single_iff (h : OrbitInput xs (cmLabel b)) :
    countCM b xs = countPBP xs (cmLabel b) ↔ 0 ∉ primitivePairs xs (cmLabel b) := by
  rw [countCM_standalone h, firstChoice]
  have := one_selection_pos h
  split <;> simp_all
  omega

/-- The remaining choices are exactly those beyond the first pair. -/
def later (xs : DualPart) (b : Bool) : PPSet :=
  (primitivePairs xs (cmLabel b)).erase 0

theorem later_factor (xs : DualPart) (b : Bool) :
    2 ^ (primitivePairs xs (cmLabel b)).card =
      firstChoice xs b * 2 ^ (later xs b).card := by
  unfold firstChoice later
  split
  · next h =>
    have he := Finset.card_erase_add_one h
    rw [← he, pow_succ, mul_comm]
  · next h => simp [h]

theorem family_size (h : OrbitInput xs (cmLabel b)) :
    (family xs (cmLabel b)).length = countCM b xs * 2 ^ (later xs b).card := by
  rw [(countPBP_decorated h).1, later_factor, countCM_standalone h]
  ac_rfl

theorem eq_all_iff (h : OrbitInput xs (cmLabel b)) :
    countCM b xs = (family xs (cmLabel b)).length ↔ later xs b = ∅ := by
  rw [family_size h]
  constructor
  · intro he
    have h₁ := Nat.eq_of_mul_eq_mul_left (countCM_pos h)
      ((Nat.mul_one (countCM b xs)).trans he)
    by_contra hn
    have hp := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hn)
    have ht := Nat.pow_lt_pow_right (by decide : 1 < 2) hp
    exact ht.ne h₁
  · rintro hx
    simp [hx]

theorem lt_all_iff (h : OrbitInput xs (cmLabel b)) :
    countCM b xs < (family xs (cmLabel b)).length ↔
      ∃ k ∈ primitivePairs xs (cmLabel b), k ≠ 0 := by
  have hle : countCM b xs ≤ (family xs (cmLabel b)).length := by
    rw [family_size h]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, eq_all_iff h, later,
    ← ne_eq, Finset.ne_empty_iff_nonempty]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (Finset.mem_erase.mp hk).2, (Finset.mem_erase.mp hk).1⟩,
    fun ⟨k, hk, hn⟩ ↦ ⟨k, Finset.mem_erase.mpr ⟨hn, hk⟩⟩⟩

end BMSZ.Counting.Legacy
