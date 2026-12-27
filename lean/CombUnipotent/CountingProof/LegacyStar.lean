import CombUnipotent.CountingProof.QuaternionicCoefficients

/-! # Good-parity quaternionic recursion in combunipotent/recursive.py

Mathematical specification of lines 36–41 and 224–263 with assertions
enabled. An unsuccessful assertion or a missing third entry returns
none. Rows are natural numbers. Sorted order is a caller precondition.
-/

namespace BMSZ.Counting.LegacyStar
open DualPart Quaternionic Orbit

variable {xs : DualPart} {x y : ℕ} {R : Type*} [CommSemiring R]

/-- Both Python assertions, with parity 1 for CS and 0 for DS. -/
def checks (xs : DualPart) (b : ℕ) : Bool :=
  xs.all (fun r ↦ r % 2 == 1) && (xs.sum % 2 == b)

private theorem sum_odd (h : ∀ r ∈ xs, r % 2 = 1) :
    xs.sum % 2 = xs.length % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih fun r hr ↦ h r (List.mem_cons_of_mem x hr)
    rw [List.sum_cons,List.length_cons]
    omega

theorem checks_iff (xs : DualPart) (b : ℕ) :
    checks xs b = true ↔ (∀ r ∈ xs, r % 2 = 1) ∧ xs.length % 2 = b := by
  simp only [checks, Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  exact and_congr_right fun h ↦ by rw [sum_odd h]

theorem checks_C (hs : xs.SortedGE) : checks xs 1 = true ↔ OrbitInput xs .C := by
  rw [checks_iff]
  constructor
  · rintro ⟨ho,hl⟩
    exact ⟨hs,fun r hr ↦ by have := ho r hr; omega,fun r hr _ ↦ ho r hr,
      fun _ ↦ hl,fun he ↦ by contradiction⟩
  · intro h
    exact ⟨fun r hr ↦ h.parity r hr (h.positive r hr),h.length_C rfl⟩

theorem checks_D (hs : xs.SortedGE) : checks xs 0 = true ↔ OrbitInput xs .D := by
  rw [checks_iff]
  constructor
  · rintro ⟨ho,hl⟩
    exact ⟨hs,fun r hr ↦ by have := ho r hr; omega,fun r hr _ ↦ ho r hr,
      fun he ↦ by contradiction,fun _ ↦ hl⟩
  · intro h
    exact ⟨fun r hr ↦ h.parity r hr (h.positive r hr),h.length_D rfl⟩

def rs_n (r s : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n+1), r^i * s^(n-i)

/-- Python floor division in line 251, including negative results. -/
def tailIndex (x y : ℕ) : ℤ := ((x : ℤ) - y) / 2 - 1

def countCS (p q : R) : DualPart → Option R
  | [] => none
  | [x] =>
    if checks [x] 1 then some (rs_n (p*p) (q*q) ((x-1)/2)) else none
  | x :: y :: xs =>
    if checks (x :: y :: xs) 1 then
      if xs = [] then none
      else if 0 ≤ tailIndex x y then
        let tail := rs_n (p*p) (q*q) (tailIndex x y).toNat
        let k := y+1
        (countCS p q xs).map fun a ↦ (p^k*q^k) * a * tail
      else some 0
    else none

/-- Scalar evaluation at (1,1). The empty case still calls CS on the tail. -/
def countDS (xs : DualPart) : Option ℕ :=
  if checks xs 0 then countCS 1 1 xs.tail else none

theorem rs_n_eq (p q : R) (n : ℕ) : rs_n (p*p) (q*q) n = Quaternionic.nu n p q := by
  rw [rs_n,Quaternionic.nu,← Fin.sum_univ_eq_sum_range]
  simp only [pow_mul,pow_two]

theorem tailIndex_iff (hx : x%2 = 1) (hy : y%2 = 1) :
    0 ≤ tailIndex x y ↔ y < x := by
  unfold tailIndex
  omega

private def factors (t : Heights) (p q : R) : R :=
  ∏ i, if t.a i ≤ t.b i then
    (p*q)^(2*t.a i) * Quaternionic.nu (t.b i - t.a i) p q else 0

private theorem factors_cons (a b : ℕ) (t : Heights) (p q : R) :
    factors (Heights.cons a b t) p q =
      (if a ≤ b then (p*q)^(2*a) * Quaternionic.nu (b-a) p q else 0) * factors t p q := by
  let u := Heights.cons a b t
  exact Fin.prod_univ_succ fun i : Fin (t.n+1) ↦
    if u.a i ≤ u.b i then (p*q)^(2*u.a i) * Quaternionic.nu (u.b i-u.a i) p q else 0

private theorem factors_empty (p q : R) : factors empty p q = 1 := by
  let _ : IsEmpty (Fin empty.n) := ⟨fun i ↦ Fin.elim0 i⟩
  exact Finset.prod_of_isEmpty _

private theorem cs_factors (h : OrbitInput xs .C) (p q : R) :
    countCS p q xs = some (factors (heights xs) p q) := by
  induction xs using List.twoStepInduction with
  | nil => have := h.length_C rfl; contradiction
  | singleton x =>
    have hx : x%2 = 1 := h.head_mod
    rw [countCS,ite_eq_left ((checks_C h.sorted).mpr h),rs_n_eq,heights,
      factors_cons,factors_empty,show (x-1)/2=x/2 by omega]
    simp
  | cons_cons x y xs ih =>
    have hx : x%2 = 1 := h.head_mod
    have hy : y%2 = 1 := h.tail.head_mod
    have ht : OrbitInput xs .C := h.tail.tail
    have hn : xs ≠ [] := by rintro rfl; have := ht.length_C rfl; contradiction
    rw [countCS,ite_eq_left ((checks_C h.sorted).mpr h),ite_eq_right hn,heights,
      factors_cons]
    by_cases hp : 0 ≤ tailIndex x y
    · have he : (tailIndex x y).toNat = x/2-(y+1)/2 := by unfold tailIndex; omega
      have hlt := (tailIndex_iff hx hy).mp hp
      rw [ite_eq_left hp,ite_eq_left (show (y+1)/2 ≤ x/2 by omega)]
      dsimp only
      rw [ih ht,Option.map_some,rs_n_eq,he,show 2*((y+1)/2) = y+1 by omega,mul_pow]
      exact congrArg some (mul_right_comm _ _ _)
    · have hle := mt (tailIndex_iff hx hy).mpr hp
      rw [ite_eq_right hp,ite_eq_right (show ¬ (y+1)/2 ≤ x/2 by omega),zero_mul]

/-- The returned polynomial, with coefficients indexed by ordered signatures. -/
theorem countCS_eq (h : OrbitInput xs .C) (p q : R) :
    countCS p q xs = some (∑ j : Fin xs.sum,
      countC xs (j.val,xs.sum-1-j.val) • (p^j.val*q^(xs.sum-1-j.val))) := by
  rw [countC_product h]
  exact cs_factors h p q

theorem countCS_one (h : OrbitInput xs .C) : countCS (1 : ℕ) 1 xs = some (rowProduct xs) := by
  rw [countCS_eq h,← sum_countC h]
  simp

theorem countDS_eq (h : OrbitInput xs .D) :
    countDS xs = if xs = [] then none else some (rowProduct xs.tail) := by
  rw [countDS,ite_eq_left ((checks_D h.sorted).mpr h)]
  cases xs with
  | nil => rfl
  | cons x xs => exact countCS_one h.tail

theorem countCS_none_iff (hs : xs.SortedGE) (p q : R) :
    countCS p q xs = none ↔ ¬ OrbitInput xs .C := by
  by_cases h : OrbitInput xs .C
  · rw [countCS_eq h]
    simp [h]
  · have hn := mt (checks_C hs).mp h
    cases xs with
    | nil => simp [countCS,h]
    | cons x xs => cases xs <;> rw [countCS,ite_eq_right hn] <;> simp [h]

theorem countDS_none_iff (hs : xs.SortedGE) :
    countDS xs = none ↔ ¬ OrbitInput xs .D ∨ xs = [] := by
  by_cases h : OrbitInput xs .D
  · rw [countDS_eq h]
    split <;> simp_all
  · rw [countDS,ite_eq_right (mt (checks_D hs).mp h)]
    simp [h]

end BMSZ.Counting.LegacyStar
