import CombUnipotent.Theory.GoodUnitaryFairBlocks

/-! # Integrality and weak fairness after removing the determinant phase -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

namespace Blocks

variable {pq : Signs} (B : Blocks pq)

/-- Dimensions strictly before and strictly after the indicated block. -/
def before (i : B.Index) : ℕ := ∑ j, if j < i then B.d j else 0

def after (i : B.Index) : ℕ := ∑ j, if i < j then B.d j else 0

theorem total_at (i : B.Index) : B.before i + B.d i + B.after i = B.lengths.sum := by
  rw [B.sum_lengths,← B.sum_d]
  have hi : B.d i = ∑ j : B.Index, if j = i then B.d j else 0 := by simp
  unfold before after
  rw [hi,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne.symm,h.not_gt]

/-- Exponent of det_i on the top exterior power of the dual
nilradical. The coefficient of twice rho(u) is its negative. -/
def exponent (i : B.Index) : ℤ := (B.before i : ℤ) - B.after i

theorem exponent_formula (i : B.Index) :
    B.exponent i = 2 * B.before i + (B.d i : ℤ) - B.lengths.sum := by
  rw [exponent,← B.total_at i]
  omega

theorem exponent_parity_iff (cv : Bool) :
    (∀ i, B.exponent i % 2 = cv.toNat) ↔ TypeA.Good cv B.lengths := by
  unfold TypeA.Good TypeA.required
  constructor
  · intro h x hx
    rw [B.lengths_eq,List.mem_ofFn] at hx
    obtain ⟨i,rfl⟩ := hx
    have hi := h i
    rw [exponent_formula] at hi
    omega
  · intro h i
    have hi := h _ (B.mem_lengths i)
    rw [exponent_formula]
    cases cv <;> simp only [Bool.toNat_false,Bool.toNat_true] at hi ⊢ <;> omega

/-- Ordinary integral powers after removing the common phase.
The equality certifying divisibility is 'double_weight'. -/
def weight (cv : Bool) (i : B.Index) : ℤ := (B.exponent i - cv.toNat) / 2

theorem double_weight {cv : Bool} (h : TypeA.Good cv B.lengths) (i : B.Index) :
    2 * B.weight cv i + cv.toNat = B.exponent i := by
  have hi := (B.exponent_parity_iff cv).mpr h i
  unfold weight
  cases cv <;> simp at hi ⊢ <;> omega

theorem integral_iff (cv : Bool) :
    (∃ l : B.Index → ℤ, ∀ i, 2 * l i + cv.toNat = B.exponent i) ↔
      TypeA.Good cv B.lengths := by
  constructor
  · rintro ⟨l,hl⟩
    apply (B.exponent_parity_iff cv).mp
    intro i
    rw [← hl]
    cases cv <;> simp
  · exact fun h ↦ ⟨B.weight cv,B.double_weight h⟩

/-- Twice the weight shifted by rho of the nilradical. -/
def shifted (l : B.Index → ℤ) (i : B.Index) : ℤ := 2 * l i - B.exponent i

def WeaklyFair (l : B.Index → ℤ) : Prop :=
  ∀ i j, i < j → 0 ≤ B.shifted l i - B.shifted l j

theorem shifted_weight {cv : Bool} (h : TypeA.Good cv B.lengths) (i : B.Index) :
    B.shifted (B.weight cv) i = -(cv.toNat : ℤ) := by
  unfold shifted
  rw [← B.double_weight h]
  ring

theorem wall {cv : Bool} (h : TypeA.Good cv B.lengths) (i j : B.Index) :
    B.shifted (B.weight cv) i - B.shifted (B.weight cv) j = 0 := by
  rw [B.shifted_weight h,B.shifted_weight h,sub_self]

theorem weaklyFair {cv : Bool} (h : TypeA.Good cv B.lengths) :
    B.WeaklyFair (B.weight cv) := fun i j _ ↦ (B.wall h i j).symm.le

end Blocks

theorem pup_fair (t : PUP) : (ofPUP t).WeaklyFair ((ofPUP t).weight t.cover) :=
  (ofPUP t).weaklyFair (pup_good t)

end BMSZ.Theory.GoodUnitary.Fair
