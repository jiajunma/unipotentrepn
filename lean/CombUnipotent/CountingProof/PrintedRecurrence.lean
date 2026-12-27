import CombUnipotent.CountingProof.SelectedRecurrence
import CombUnipotent.CountingProof.Quaternionic

/-!
# The primitive-pair test and the polynomials of Counting §10.6

The paper branches on membership in the set of primitive pairs. The counting
algorithm branches on strict inequality. At the terminal odd pair in type D
these differ, but the two formulas agree on the empty inner diagram.
-/

namespace DualPart
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ}

/-- At the end of a D partition the empty inner triple is (1,0,0).
Both branches then give the same shifted tail. -/
theorem step_primitive (h : OrbitInput (x :: y :: dp) (bdLabel b)) (k z : ℕ) (c : TailClass) :
    (step k z (decide (first dp < y)) (recurse b dp)).get c =
    (step k z (decide (0 ∈ primitivePairs (x :: y :: dp) (bdLabel b))) (recurse b dp)).get c := by
  have hi := mem_primitivePairs_of_goodParity h.parity 0
  have hr := h.regular
  cases dp with
  | nil =>
    cases b
    · simp [bdLabel, RootType.pairStart, row, hr, oddRows] at hi
      have hz (l : Terms) : product z l [] = [] := by
        induction l <;> simp_all only [product, List.flatMap_cons, List.flatMap_nil,
          shift, List.map_nil, List.nil_append]
      simp [bdLabel, hi, step_get, recurse, Triple.all, hz]
    · simp [bdLabel, RootType.pairStart, row, hr, oddRows] at hi
      simp [bdLabel, hi, first]
  | cons a l =>
    have ha := h.tail.tail.head_pos
    cases b <;> simp [bdLabel, RootType.pairStart, row, hr, oddRows, ha] at hi <;>
      simp [bdLabel, hi, first]

/-- Proposition 10.11 with its own primitive-pair test, the corrected shift
and the actual twice-descended selection. Each monomial retains its multiplicity. -/
theorem prop_10_11_primitive (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (c : TailClass) :
    ((byTail (x :: y :: dp) b w).get c).Perm
      ((step ((x-y)/2+1) (y-1) (decide (0 ∈ primitivePairs (x :: y :: dp) (bdLabel b)))
        (byTail dp b w.descendCM)).get c) := by
  apply (prop_10_11_all h hw c).trans
  rw [recurse_pair, step_primitive h, step_get, step_get]
  have hh := bd_rest h
  have hs := h.double_selection hw
  symm
  split
  · exact product_perm (byTail_recurse_all hh hs) _ _
  · exact (product_perm (prop_10_11_all hh hs .DD) _ _).append
      (product_perm (prop_10_11_all hh hs .RC) _ _)

end DualPart

namespace SignatureCounts

variable {R : Type*} [CommSemiring R]

/-- The argument counts summands. In particular, zero terms encode ν at index −1. -/
def nuSum (n : ℕ) (p q : R) : R :=
  ∑ i : Fin n, p ^ (2*i.val) * q ^ (2*(n-1-i.val))

theorem nuSum_succ (k : ℕ) (p q : R) : nuSum (k+1) p q = Quaternionic.nu k p q := by
  simp [nuSum, Quaternionic.nu]

theorem evaluate_nuTerms (k : ℕ) (p q : R) :
    evaluate (nuTerms k) p q = nuSum k p q := by
  rw [evaluate, nuTerms, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ p ^ (2*i) * q ^ (2*(k-1-i))) k).symm

theorem evaluate_shift (u : Exponent) (l : Terms) (p q : R) :
    evaluate (shift u l) p q = p ^ u.1 * q ^ u.2 * evaluate l p q := by
  rw [evaluate, shift, List.map_map, evaluate, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply, pow_add, mul_assoc, mul_left_comm]

theorem evaluate_append (l r : Terms) (p q : R) :
    evaluate (l ++ r) p q = evaluate l p q + evaluate r p q := by
  simp [evaluate]

/-- The unrestricted D tail factors on page 72. -/
def tailFactor (k : ℕ) (p q : R) : TailClass → R
  | .DD => p*q*nuSum k p q + p^2*q^2*nuSum (k-1) p q
  | .RC => (p^2+p*q)*nuSum k p q
  | .SS => q^(2*k)

/-- The factors h for the second summand of Proposition 10.11(b). -/
def blockedFactor (k : ℕ) (p q : R) : TailClass → R
  | .DD => (p^2*q^2+p*q^3)*nuSum (k-1) p q
  | .RC => p*q*nuSum k p q + p^2*q^2*nuSum (k-1) p q
  | .SS => q^(2*k)

/-- The single-row B factors, with k = 0 allowed. -/
def singleFactor (k : ℕ) (p q : R) : TailClass → R
  | .DD => (p^2*q+p*q^2)*nuSum k p q
  | .RC => p*nuSum (k+1) p q + p^2*q*nuSum k p q
  | .SS => q^(2*k+1)

private theorem evaluate_singleton (u : Exponent) (p q : R) :
    evaluate [u] p q = p^u.1 * q^u.2 := by simp [evaluate]

theorem evaluate_tailD (k : ℕ) (p q : R) (c : TailClass) :
    evaluate ((tailD k).get c) p q = tailFactor k p q c := by
  cases c <;> simp [tailD, Triple.get, evaluate_append, evaluate_shift, evaluate_nuTerms,
    evaluate_singleton, tailFactor, add_mul]

theorem evaluate_blocked (k : ℕ) (p q : R) (c : TailClass) :
    evaluate ((blocked k).get c) p q = blockedFactor k p q c := by
  cases c <;> simp [blocked, Triple.get, evaluate_append, evaluate_shift, evaluate_nuTerms,
    evaluate_singleton, blockedFactor, add_mul]

theorem evaluate_singleB (k : ℕ) (p q : R) (c : TailClass) :
    evaluate ((singleB k).get c) p q = singleFactor k p q c := by
  cases c <;> simp [singleB, Triple.get, evaluate_append, evaluate_shift, evaluate_nuTerms,
    evaluate_singleton, singleFactor, add_mul]

end SignatureCounts

namespace DualPart
open SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ} {R : Type*} [CommSemiring R]

/-- The two polynomial identities of Proposition 10.11 with shift r₂−1,
using the primitive set for the guard and the chosen subset for descent. -/
theorem prop_10_11_expanded (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (c : TailClass) (p q : R) :
    let k := (x-y)/2+1
    let f := byTail dp b w.descendCM
    evaluate ((byTail (x :: y :: dp) b w).get c) p q =
      (p*q)^(y-1) * (if 0 ∈ primitivePairs (x :: y :: dp) (bdLabel b) then
        tailFactor k p q c * evaluate f.all p q
      else
        tailFactor k p q c * evaluate f.d p q + blockedFactor k p q c * evaluate f.cr p q) := by
  dsimp only
  have he := prop_10_11_primitive h hw c
  rw [show evaluate _ p q = evaluate _ p q from (he.map _).sum_eq, step_get]
  simp only [decide_eq_true_eq]
  split <;> simp only [evaluate_append, evaluate_product,
    evaluate_tailD, evaluate_blocked, mul_add, mul_assoc]

end DualPart

namespace SignatureCounts

private theorem shift_nodup (u : Exponent) (k : ℕ) : (shift u (nuTerms k)).Nodup := by
  rw [shift, nuTerms, List.map_map]
  refine List.nodup_range.map ?_
  intro i j he
  simp only [Function.comp_apply, Prod.mk.injEq] at he
  omega

private theorem shift_pair_nodup (u v : Exponent) (k l : ℕ) (h : u.1 % 2 ≠ v.1 % 2) :
    (shift u (nuTerms k) ++ shift v (nuTerms l)).Nodup := by
  refine (shift_nodup u k).append (shift_nodup v l) ?_
  intro a ha hb
  exact h (((mem_shift_nu a u k).mp ha).2.2.1.symm.trans ((mem_shift_nu a v l).mp hb).2.2.1)

/-- The possible first exponents in an unrestricted or restricted tail of length k. -/
def tailInterval (k : ℕ) (tight : Bool) : TailClass → Finset ℕ
  | .DD => Finset.Icc 1 (2*k-1-tight.toNat)
  | .RC => Finset.Icc 1 (2*k-tight.toNat)
  | .SS => {0}

def tailTerms (k : ℕ) (tight : Bool) (c : TailClass) : Terms :=
  if tight then (blocked k).get c else (tailD k).get c

theorem tailTerms_nodup (k : ℕ) (tight : Bool) (c : TailClass) :
    (tailTerms k tight c).Nodup := by
  cases tight <;> cases c <;> simp only [tailTerms, blocked, tailD, Triple.get,
    Bool.false_eq_true, ↓reduceIte]
  all_goals first | exact shift_pair_nodup _ _ _ _ (by decide) | exact List.nodup_singleton _

theorem mem_tailTerms {k : ℕ} (hk : 0 < k) (tight : Bool) (c : TailClass) (v : Exponent) :
    v ∈ tailTerms k tight c ↔ v.1 ∈ tailInterval k tight c ∧ v.1 + v.2 = 2*k := by
  cases tight <;> cases c <;>
    simp [tailTerms, tailInterval, mem_blocked _ _ hk, mem_tailD, Range, HasSC] <;> omega

/-- Coefficient at u contributed by the interval of first exponents.
The two bounds discard negative exponents before natural subtraction. -/
def tailSum (k z : ℕ) (tight : Bool) (c : TailClass) (f : Terms) (u : Exponent) : ℕ :=
  ∑ i ∈ tailInterval k tight c, if z+i ≤ u.1 ∧ z+(2*k-i) ≤ u.2 then
    coeff f (u.1-(z+i), u.2-(z+(2*k-i))) else 0

theorem coeff_tail_product {k : ℕ} (hk : 0 < k) (z : ℕ) (tight : Bool) (c : TailClass)
    (f : Terms) (u : Exponent) :
    coeff (product z (tailTerms k tight c) f) u = tailSum k z tight c f u := by
  rw [coeff_product, tailSum]
  refine Finset.sum_bij (fun v _ ↦ v.1) ?_ ?_ ?_ ?_
  · intro v hv
    exact ((mem_tailTerms hk tight c v).mp (List.mem_toFinset.mp hv)).1
  · intro v hv w hw he
    have := ((mem_tailTerms hk tight c v).mp (List.mem_toFinset.mp hv)).2
    have := ((mem_tailTerms hk tight c w).mp (List.mem_toFinset.mp hw)).2
    exact Prod.ext he (by omega)
  · intro i hi
    have hi' : i ≤ 2*k := by
      cases c <;> simp [tailInterval] at hi <;> omega
    exact ⟨(i,2*k-i), List.mem_toFinset.mpr ((mem_tailTerms hk tight c _).mpr
      ⟨hi, Nat.add_sub_of_le hi'⟩), rfl⟩
  · intro v hv
    have hm := List.mem_toFinset.mp hv
    have hd := ((mem_tailTerms hk tight c v).mp hm).2
    rw [coeff, List.count_eq_one_of_mem (tailTerms_nodup _ _ _) hm, one_mul,
      show 2*k-v.1 = v.2 by omega]

end SignatureCounts

namespace DualPart
open SignatureCounts

/-- The ordered-signature coefficient in either branch is a sum over one
or two explicit integer intervals, with no tail multiplicity factor. -/
theorem prop_10_11_coefficient {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ}
    (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (c : TailClass) (u : Exponent) :
    let k := (x-y)/2+1
    let f := byTail dp b w.descendCM
    coeff ((byTail (x :: y :: dp) b w).get c) u =
      if 0 ∈ primitivePairs (x :: y :: dp) (bdLabel b) then
        tailSum k (y-1) false c f.all u
      else
        tailSum k (y-1) false c f.d u + tailSum k (y-1) true c f.cr u := by
  dsimp only
  rw [coeff, (prop_10_11_primitive h hw c).count_eq, step_get]
  simp only [decide_eq_true_eq]
  split
  · exact coeff_tail_product (Nat.succ_pos _) _ false _ _ _
  · rw [List.count_append]
    exact congrArg₂ (· + ·) (coeff_tail_product (Nat.succ_pos _) _ false _ _ _)
      (coeff_tail_product (Nat.succ_pos _) _ true _ _ _)

end DualPart
