import CombUnipotent.CountingProof.SplitZero
import CombUnipotent.CountingProof.LegacyFirstChoice
import CombUnipotent.CountingProof.LegacyStarPolynomial
import CombUnipotent.CountingProof.QuaternionicSupportMixed
import CombUnipotent.MYD.FixedFormCount

/-!
# The ordinary Python counters at one ordered signature

The orthogonal functions keep the two indeterminates. For C and M the
only possible ordered signature is balanced. We separate the choices
already counted by the program from those still to be made in (8.15).
-/

noncomputable section
namespace BMSZ.Counting.Legacy
open DualPart SignatureCounts Orbit MvPolynomial
open Analysis (Kind)
open LegacyStar (RingPQ exponent term_coeff)

variable {b : Bool} {xs : DualPart} {s : Kind} {z : Signs}

theorem list_coeff (l : Terms) (z : Signs) :
    (evaluate l (X false : RingPQ) (X true)).coeff (exponent z) =
      (SignatureCounts.coeff l z : ℤ) := by
  induction l with
  | nil => simp [evaluate, SignatureCounts.coeff]
  | cons x l ih =>
    have ht : ((X false : RingPQ) ^ x.1 * X true ^ x.2).coeff (exponent z) =
        if x = z then 1 else 0 := by simpa using term_coeff 1 x.1 x.2 z
    rw [show evaluate (x :: l) (X false : RingPQ) (X true) =
      X false ^ x.1 * X true ^ x.2 + evaluate l (X false) (X true) by
        simp [evaluate], AddMonoidAlgebra.coeff_add, add_apply, ht, ih]
    by_cases he : x = z <;> simp [SignatureCounts.coeff, he, add_comm]

/-- The sum of DD, RC, SS before setting either indeterminate to one. -/
def bdPolynomial (b : Bool) (xs : DualPart) : RingPQ :=
  total (countBD b (X false) (X true) xs)

theorem polynomial_coeff (h : OrbitInput xs (bdLabel b)) (z : Signs) :
    (bdPolynomial b xs).coeff (exponent z) = (bdCount b xs z : ℤ) := by
  have he : ∅ ∈ selections xs (bdLabel b) := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [bdPolynomial, countBD_sum h he, list_coeff, bdCount_eq h he]

/-- The ordinary counters, read at an admissible signature. The two
quaternionic branches have their own partial functions in LegacyStar. -/
def value (xs : DualPart) (s : Kind) (z : Signs) : ℤ :=
  match s with
  | .B => (bdPolynomial true xs).coeff (exponent z)
  | .D => (bdPolynomial false xs).coeff (exponent z)
  | .C => countCM false xs
  | .M => countCM true xs
  | .Cstar | .Dstar => 0

def included (xs : DualPart) : Kind → ℕ
  | .C => firstChoice xs false
  | .M => firstChoice xs true
  | _ => 1

def remaining (xs : DualPart) : Kind → PPSet
  | .C => later xs false
  | .M => later xs true
  | s => primitivePairs xs (root s)

theorem value_eq (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hq : quaternionic s = false) :
    value xs s z = ((included xs s * specialCount xs s z : ℕ) : ℤ) := by
  rw [viaRecurrence_eq h]
  cases s with
  | B => rw [value, polynomial_coeff (b := true) h]; simp [included, viaRecurrence]
  | D => rw [value, polynomial_coeff (b := false) h]; simp [included, viaRecurrence]
  | C =>
    have hz₁ : z.1 = z.2 := hz.allowed
    have hz₂ : z.1 + z.2 = orbitDim xs (cmLabel false) := hz.dimension
    have he : (orbitDim xs (cmLabel false) / 2, orbitDim xs (cmLabel false) / 2) = z :=
      Prod.ext (by simp; omega) (by simp; omega)
    rw [value, countCM_standalone (b := false) h, viaRecurrence, cmCount]
    simp only [he, ↓reduceIte]
    rfl
  | M =>
    have hz₁ : z.1 = z.2 := hz.allowed
    have hz₂ : z.1 + z.2 = orbitDim xs (cmLabel true) := hz.dimension
    have he : (orbitDim xs (cmLabel true) / 2, orbitDim xs (cmLabel true) / 2) = z :=
      Prod.ext (by simp; omega) (by simp; omega)
    rw [value, countCM_standalone (b := true) h, viaRecurrence, cmCount]
    simp only [he, ↓reduceIte]
    rfl
  | Cstar | Dstar => contradiction

theorem decoration_factor (xs : DualPart) (hq : quaternionic s = false) :
    decorations xs s = included xs s * 2 ^ (remaining xs s).card := by
  rw [decorations, hq, ite_eq_right (by decide)]
  cases s with
  | B | D => simp [included, remaining]
  | C => exact later_factor xs false
  | M => exact later_factor xs true
  | Cstar | Dstar => contradiction

theorem count_factor (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hq : quaternionic s = false) (i : Branch) :
    (count xs s z i : ℤ) = value xs s z * 2 ^ (remaining xs s).card := by
  rw [value_eq h hz hq, count_eq h.dualOrbit, good_only (s := s) h,
    goodCount, decoration_factor xs hq]
  push_cast
  ac_rfl

theorem checked (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hq : quaternionic s = false) (i : Branch) :
    (count? xs s z i).map Nat.cast =
      some (value xs s z * 2 ^ (remaining xs s).card) := by
  have hv : DualOrbit xs (root s) ∧ Form xs s z := ⟨h.dualOrbit, hz⟩
  rw [count?, ite_eq_left hv, Option.map_some, count_factor h hz hq]

theorem value_nonneg (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hq : quaternionic s = false) : 0 ≤ value xs s z := by
  rw [value_eq h hz hq]
  positivity

theorem value_positive_iff (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hq : quaternionic s = false) (i : Branch) :
    0 < value xs s z ↔ Supported xs s z i := by
  have hc : 0 < (count xs s z i : ℤ) ↔ Supported xs s z i := by
    exact_mod_cast count_positive_iff h.dualOrbit hz i
  rw [count_factor h hz hq] at hc
  rw [← hc, mul_pos_iff_of_pos_right (by positivity)]

/-- A missing choice is observable precisely at a supported form. -/
theorem lt_count_iff (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hq : quaternionic s = false) (i : Branch) :
    value xs s z < (count xs s z i : ℤ) ↔
      Supported xs s z i ∧ (remaining xs s).Nonempty := by
  rw [count_factor h hz hq, ← value_positive_iff h hz hq i]
  by_cases hv : 0 < value xs s z
  · rw [and_iff_right hv]
    constructor
    · intro hlt
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he] at hlt
      simp at hlt
    · intro he
      have hp : 1 < (2 : ℤ) ^ (remaining xs s).card :=
        one_lt_pow₀ (by decide) (Finset.card_pos.mpr he).ne'
      exact lt_mul_of_one_lt_right hv hp
  · have he := le_antisymm (le_of_not_gt hv) (value_nonneg h hz hq)
    simp [he]

theorem eq_count_iff (h : OrbitInput xs (root s)) (hz : Form xs s z)
    (hq : quaternionic s = false) (i : Branch) :
    value xs s z = (count xs s z i : ℤ) ↔
      ¬Supported xs s z i ∨ remaining xs s = ∅ := by
  have hle : value xs s z ≤ (count xs s z i : ℤ) := by
    rw [count_factor h hz hq]
    exact le_mul_of_one_le_right (value_nonneg h hz hq) (one_le_pow₀ (by decide))
  rw [show value xs s z = (count xs s z i : ℤ) ↔ ¬value xs s z < (count xs s z i : ℤ) from
    ⟨fun he => he.not_lt, fun hn => le_antisymm hle (le_of_not_gt hn)⟩, lt_count_iff h hz hq]
  rw [not_and_or, Finset.not_nonempty_iff_eq_empty]

/-- Apply the original three polynomial expressions to the whole
family of split zero orbits, retaining the three separate coefficients. -/
theorem split_classes {n : ℕ} (hn : 0 < n) (t : TailClass) :
    (countBD false (X false : RingPQ) (X true) (List.replicate (2*n) 1) t).coeff
        (exponent (n,n)) =
      ((match t with
        | .DD => 1
        | .RC => n
        | .SS => n-1 : ℕ) : ℤ) := by
  rw [countBD_eq, atWeights, list_coeff, SplitZero.split_entries hn]
  cases t <;> rfl

theorem split_sum {n : ℕ} (hn : 0 < n) :
    value (List.replicate (2*n) 1) .D (n,n) = 2 * (n : ℤ) := by
  rw [value, bdPolynomial, total]
  simp only [AddMonoidAlgebra.coeff_add, add_apply, split_classes hn]
  omega

section
variable {R : Type*} [CommSemiring R]

/-- Retain both formal variables. This identity uses only the branch
conditions of the legacy recursion on a string of unit rows. -/
theorem split_triple (p q : R) (k : ℕ) :
    let f := countBD false p q (List.replicate (2 * (k+1)) 1)
    f .DD = (p*q)^(k+1) ∧
    f .RC = ((k:R)+1) * (p*p+p*q) * (p*q)^k ∧
    f .SS = ((k:R)+1) * (q*q) * (p*q)^k + (k:R) * (p*q)^(k+1) := by
  have h (n : ℕ) : List.replicate (2 * (n + 1)) (1 : ℕ) =
      1 :: 1 :: List.replicate (2*n) 1 := by
    rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ]
  have hr : rs p q 1 = 1 := by simp [rs]
  have hz : rs p q 0 = 0 := by simp [rs]
  dsimp only
  induction k with
  | zero =>
    rw [h, List.replicate_zero]
    simp [countBD, loop, total, plain, hr, hz, add_comm]
  | succ k ih =>
    obtain ⟨hd,hrc,_⟩ := ih
    have hh : (List.replicate (2 * (k+1)) (1 : ℕ)).head? = some 1 := by rw [h]; rfl
    rw [h (k+1), countBD]
    simp only [loop, hh, Option.getD_some, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_self, Nat.zero_div, Nat.zero_add, pow_zero, one_mul, mul_one,
      plain, restricted, hr, hz, hd, hrc, Nat.cast_add, Nat.cast_one]
    constructor
    · ring
    constructor <;> ring

/-- Equivalently, the legacy DD+RC+SS polynomial factors completely. -/
theorem split_polynomial (p q : R) (k : ℕ) :
    total (countBD false p q (List.replicate (2 * (k+1)) 1)) =
      ((k:R)+1) * (p+q)^2 * (p*q)^k := by
  obtain ⟨hd,hr,hs⟩ := split_triple p q k
  rw [total,hd,hr,hs]
  ring

end

end BMSZ.Counting.Legacy
