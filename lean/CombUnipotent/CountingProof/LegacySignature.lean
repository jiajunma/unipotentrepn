import CombUnipotent.CountingProof.PrintedRecurrence
import CombUnipotent.CountingProof.OrdinaryCount

/-!
# The ordinary signature polynomial in combunipotent/recursive.py

The original functions use a polynomial in two indeterminates.
We evaluate the same expressions in any commutative semiring.
The parameter of `rs` is the number of terms, including zero for an
empty Python range. The orthogonal recursions count one selection.
-/

namespace BMSZ.Counting.Legacy
open DualPart SignatureCounts

variable {R : Type*} [CommSemiring R] {b : Bool} {xs : DualPart} {w : PPSet}

/-- The loop in rs_n(r,s,m-1), with r = p^2 and s = q^2. -/
def rs (p q : R) (m : ℕ) : R :=
  ∑ i : Fin m, (p*p)^i.val * (q*q)^(m-1-i.val)

theorem rs_eq (p q : R) (m : ℕ) : rs p q m = nuSum m p q := by
  simp only [rs, nuSum, pow_mul, sq]

def plain (p q : R) (k : ℕ) : TailClass → R
  | .DD => rs p q k * (p*q) + rs p q (k-1) * (p*q) * (p*q)
  | .RC => rs p q k * (p*q) + (p*p) * rs p q k
  | .SS => (q*q)^k

def restricted (p q : R) (k : ℕ) : TailClass → R
  | .DD => rs p q (k-1) * (p*q) * (p*q) + (q*q) * rs p q (k-1) * (p*q)
  | .RC => rs p q k * (p*q) + (q*q) * rs p q (k-1) * (p*p)
  | .SS => (q*q)^k

def firstB (p q : R) (k : ℕ) : TailClass → R
  | .DD => (p*q) * (p+q) * rs p q k
  | .RC => p * rs p q (k+1) + q * (p*p) * rs p q k
  | .SS => q * (q*q)^k

theorem plain_eq (p q : R) (k : ℕ) (t : TailClass) :
    plain p q k t = tailFactor k p q t := by
  cases t <;> simp [plain, tailFactor, rs_eq, mul_pow, pow_mul, sq, add_mul,
    mul_assoc, mul_comm, mul_left_comm, add_comm]

theorem restricted_eq (p q : R) (k : ℕ) (t : TailClass) :
    restricted p q k t = blockedFactor k p q t := by
  cases t <;> simp [restricted, blockedFactor, rs_eq, mul_pow, pow_mul, show q^3 = q*q*q by
    rw [pow_succ, sq], sq, add_mul, mul_assoc, mul_comm, mul_left_comm]

theorem firstB_eq (p q : R) (k : ℕ) (t : TailClass) :
    firstB p q k t = singleFactor k p q t := by
  cases t <;> simp [firstB, singleFactor, rs_eq, mul_pow, pow_add, pow_mul, sq, add_mul, mul_add,
    mul_assoc, mul_comm, mul_left_comm]

def total (f : TailClass → R) : R := f .DD + f .RC + f .SS

def loop (p q : R) (k y : ℕ) (strict : Bool) (f : TailClass → R) (t : TailClass) : R :=
  if strict then
    (p^(y-1)*q^(y-1)) * total f * plain p q k t
  else
    (f .DD * plain p q k t + f .RC * restricted p q k t) * (p^(y-1)*q^(y-1))

def atWeights (p q : R) (f : Triple) (t : TailClass) : R :=
  evaluate (f.get t) p q

theorem total_atWeights (p q : R) (f : Triple) :
    total (atWeights p q f) = evaluate f.all p q := by
  simp only [total, atWeights, Triple.get, Triple.all, evaluate_append]

theorem loop_eq (p q : R) (k y : ℕ) (strict : Bool) (f : Triple) (t : TailClass) :
    loop p q k y strict (atWeights p q f) t =
      atWeights p q (step k (y-1) strict f) t := by
  simp only [loop, total_atWeights, plain_eq, restricted_eq]
  unfold atWeights
  rw [step_get]
  cases strict <;> simp [show f.get .DD = f.d from rfl, show f.get .RC = f.cr from rfl,
    evaluate_append, evaluate_product, evaluate_tailD,
    evaluate_blocked, mul_pow, mul_add, mul_assoc, mul_comm, mul_left_comm]

/-- The input guard excludes one-row D. Missing R3 has value zero
for the strict comparison since the second row is positive. -/
def countBD (b : Bool) (p q : R) : DualPart → TailClass → R
  | [] => if b then firstB p q 0 else fun t ↦ if t = .DD then 1 else 0
  | [x] => if b then firstB p q (x/2) else plain p q (x/2+1)
  | x :: y :: rest =>
    loop p q ((x-y)/2+1) y (decide (y > rest.head?.getD 0)) (countBD b p q rest)

theorem countBD_eq (b : Bool) (p q : R) (xs : DualPart) :
    countBD b p q xs = atWeights p q (recurse b xs) := by
  match xs with
  | [] =>
    funext t
    cases b
    · cases t <;> simp [countBD, atWeights, recurse, Triple.get, evaluate]
    · simp only [countBD, recurse, ↓reduceIte, atWeights, firstB_eq, evaluate_singleB]
  | [x] =>
    funext t
    cases b <;> simp [countBD, recurse, atWeights, firstB_eq, evaluate_singleB,
      plain_eq, evaluate_tailD]
  | x :: y :: rest =>
    rw [countBD, recurse, countBD_eq b p q rest]
    exact funext (loop_eq _ _ _ _ _ _)

/-- Every coefficient, with the tail class still visible. -/
theorem countBD_class (h : OrbitInput xs (bdLabel b))
    (hw : w ∈ selections xs (bdLabel b)) (p q : R) (t : TailClass) :
    countBD b p q xs t = evaluate ((byTail xs b w).get t) p q := by
  rw [countBD_eq, atWeights, evaluate, evaluate]
  exact ((prop_10_11_all h hw t).symm.map _).sum_eq

/-- Adding DD, RC and SS gives the polynomial for a single selection.
Type B combines both tags. -/
theorem countBD_sum (h : OrbitInput xs (bdLabel b))
    (hw : w ∈ selections xs (bdLabel b)) (p q : R) :
    total (countBD b p q xs) =
      evaluate (if b then termsB xs w else signatureTerms xs .D w) p q := by
  have hp := (byTail_recovers h hw).all
  have ht : (bdList xs b w).map PBP.signature =
      (if b then termsB xs w else signatureTerms xs .D w) := by
    cases b <;> simp [bdList, termsB, signatureTerms]
  rw [ht] at hp
  rw [countBD_eq, total_atWeights, evaluate, evaluate]
  exact (hp.symm.map _).sum_eq

theorem countBD_coeff (h : OrbitInput xs (bdLabel b))
    (hw : w ∈ selections xs (bdLabel b)) (p q : R) :
    total (countBD b p q xs) =
      ∑ u ∈ (if b then termsB xs w else signatureTerms xs .D w).toFinset,
        (bdCount b xs u : R) * (p ^ u.1 * q ^ u.2) := by
  rw [countBD_sum h hw, evaluate_coeff]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [bdCount_eq h hw]

end BMSZ.Counting.Legacy
