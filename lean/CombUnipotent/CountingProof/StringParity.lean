import CombUnipotent.CountingProof.WeightCoset

/-! # The string parity test of Counting, Lemma 2.7

We work on the diagonal entries of the neutral element. The sign of a
doubled weight x is (-1)^x. In the dual of the unitary cover, a single
common sign change is permitted on the entire diagonal. -/

namespace BMSZ.Counting.Roots
open Orbit Diagonal

variable {μ : YoungDiagram} {xs : DualPart} {e n : ℕ} {f : Family}

/-- The top cell of each nonempty string already determines its parity. -/
theorem string_coset_iff (he : e < 2) :
    Coset (1-e) (stringWeight (μ := μ)) ↔
      ∀ j, μ.colLen j ≠ 0 → μ.colLen j % 2 = e := by
  refine ⟨fun h j hj ↦ ?_, string_coset he⟩
  have hc : (0,j) ∈ μ.cells := by
    rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen]
    omega
  have hd := h ⟨(0,j),hc⟩
  simp only [stringWeight] at hd
  omega

/-- Statement with the row convention of (2.2). -/
theorem coset_rows_iff (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (he : e < 2) :
    Coset (1-e) (stringWeight (μ := diagram xs hs)) ↔ ∀ x ∈ xs, x % 2 = e := by
  refine ⟨fun h x hx ↦ ?_, coset_rows hs he⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  have hj' : (diagram xs hs).colLen j = xs[j] := by
    rw [column_diagram,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    rfl
  have hz := hp _ (List.getElem_mem hj)
  simpa only [hj'] using (string_coset_iff he).mp h j (by rw [hj']; omega)

/-- Only the empty list can have both constant parities. -/
theorem coset_both_iff (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) :
    Coset 0 (stringWeight (μ := diagram xs hs)) ∧
      Coset 1 (stringWeight (μ := diagram xs hs)) ↔ xs = [] := by
  have h₀ := coset_rows_iff hs hp (show 1 < 2 by decide)
  have h₁ := coset_rows_iff hs hp (show 0 < 2 by decide)
  change (Coset 0 _ ↔ _) at h₀
  change (Coset 1 _ ↔ _) at h₁
  rw [h₀,h₁]
  cases xs with
  | nil => simp
  | cons a xs =>
    simp only [List.forall_mem_cons, List.cons_ne_nil, iff_false]
    omega

/-- The principal strings in the standard dual representation. In type D
the positive-rank partition ends in a singleton. -/
def principalRows (n : ℕ) : Family → DualPart
  | .classical .B | .classical .M => if n = 0 then [] else [2*n]
  | .classical .C | .classical .Cstar => [2*n+1]
  | .classical .D | .classical .Dstar => if n = 0 then [] else [2*n-1,1]
  | _ => if n = 0 then [] else [n]

/-- The principal GL string has length n also for the unitary cover. -/
def principalParity (n : ℕ) : Family → ℕ
  | .classical s => goodBit n (.classical s)
  | _ => n % 2

theorem principalParity_lt (n : ℕ) (f : Family) : principalParity n f < 2 := by
  cases f with
  | classical s => exact bit_lt n (.classical s)
  | _ => exact Nat.mod_lt _ (by decide)

theorem principal_rows_parity (n : ℕ) (f : Family) :
    ∀ d ∈ principalRows n f, 0 < d ∧ d % 2 = principalParity n f := by
  cases f with
  | classical s =>
    cases s <;> by_cases h : n = 0 <;>
      simp [principalRows,principalParity,h,goodBit,DualPart.oddRows,root] <;> omega
  | _ =>
    by_cases h : n = 0 <;> simp [principalRows,principalParity,h]
    omega

/-- The rank constraint is exactly the one in the group table of §2.3. -/
theorem principalParity_eq (hc : f ≠ .cover) (hh : f = .AH → n % 2 = 0) :
    principalParity n f = goodBit n f := by
  cases f <;> simp_all [principalParity, goodBit]

/-- The sign of a doubled integral eigenvalue. -/
def stringSign (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1

theorem stringSign_eq (x y : ℤ) :
    stringSign x = stringSign y ↔ x % 2 = y % 2 := by
  unfold stringSign
  split_ifs <;> simp <;> omega

theorem stringSign_neg (x y : ℤ) :
    stringSign x = -stringSign y ↔ x % 2 ≠ y % 2 := by
  unfold stringSign
  split_ifs <;> simp <;> omega

/-- The central sign is constant along every principal string. -/
theorem principal_sign (n : ℕ) (f : Family) {d : ℕ} (hd : d ∈ principalRows n f) (j : ℕ) :
    stringSign ((d : ℤ) - 1 - 2*j) = stringSign (1 - (principalParity n f : ℤ)) := by
  rw [stringSign_eq]
  have := (principal_rows_parity n f d hd).2
  omega

/-- In the quotient by {±1} one common sign change on all entries is allowed. -/
def MatchesPrincipal (n : ℕ) (f : Family) (μ : YoungDiagram) : Prop :=
  let σ := stringSign (1 - (principalParity n f : ℤ))
  (∀ d : ↥μ.cells, stringSign (stringWeight d) = σ) ∨
    (f = .cover ∧ ∀ d : ↥μ.cells, stringSign (stringWeight d) = -σ)

theorem matchesPrincipal_iff (n : ℕ) (f : Family) (μ : YoungDiagram) :
    MatchesPrincipal n f μ ↔
      Coset (1 - principalParity n f) (stringWeight (μ := μ)) ∨
      (f = .cover ∧ Coset (principalParity n f) (stringWeight (μ := μ))) := by
  have hp := principalParity_lt n f
  simp only [MatchesPrincipal, stringSign_eq, stringSign_neg, Coset]
  apply or_congr _ (and_congr_right' _)
  all_goals apply forall_congr'; intro i; omega

/-- Lemma 2.7(a), with analytic integrality tested on diagonal signs. -/
theorem lemma_2_7_regular (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x)
    (hc : f ≠ .cover) (hh : f = .AH → n % 2 = 0) :
    MatchesPrincipal n f (diagram xs hs) ↔ ∀ x ∈ xs, x % 2 = goodBit n f := by
  simp only [matchesPrincipal_iff, hc, false_and, or_false, principalParity_eq hc hh]
  exact coset_rows_iff hs hp (bit_lt n f)

/-- Lemma 2.7(b) allows either uniform parity, including the one opposite
to the required good parity. -/
theorem lemma_2_7_cover (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (n : ℕ) :
    MatchesPrincipal n .cover (diagram xs hs) ↔
      ∀ x ∈ xs, ∀ y ∈ xs, x % 2 = y % 2 := by
  have h := principalParity_lt n .cover
  let e := principalParity n .cover
  have he : e < 2 := h
  have hk := coset_rows_iff hs hp (show 1 - e < 2 by omega)
  rw [show 1 - (1 - e) = e by omega] at hk
  rw [matchesPrincipal_iff, and_iff_right rfl, coset_rows_iff hs hp h, hk]
  constructor
  · rintro (hu|hu) x hx y hy <;> exact (hu x hx).trans (hu y hy).symm
  · intro hu
    by_cases h₀ : ∀ x ∈ xs, x % 2 = e
    · exact .inl h₀
    · push Not at h₀
      obtain ⟨x,hx,hne⟩ := h₀
      exact .inr fun y hy ↦ by rw [← hu x hx y hy]; omega

/-- The integer sign is the actual exponential in Definition 2.4 on a
single doubled weight. Negative weights use the same division by two. -/
theorem stringSign_exp (x : ℤ) :
    Complex.exp ((x : ℂ) * (Real.pi * Complex.I)) = (stringSign x : ℂ) := by
  have he : (x : ℂ) = ((x / 2 : ℤ) : ℂ) * 2 + ((x % 2 : ℤ) : ℂ) := by
    exact_mod_cast (show x = x / 2 * 2 + x % 2 by omega)
  rw [he,add_mul,mul_assoc,← mul_assoc (2 : ℂ),Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I,one_mul]
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h|h <;>
    simp [stringSign,h,Complex.exp_pi_mul_I]

/-- The principal exponential on any of its strings. -/
theorem principal_exp (n : ℕ) (f : Family) {d : ℕ} (hd : d ∈ principalRows n f) (j : ℕ) :
    Complex.exp ((((d : ℤ) - 1 - 2*j : ℤ) : ℂ) * (Real.pi * Complex.I)) =
      (stringSign (1 - (principalParity n f : ℤ)) : ℂ) := by
  rw [stringSign_exp,principal_sign n f hd]

/-- Compare all the diagonal exponentials at once. The quotient in the
dual of the unitary cover permits one simultaneous sign change. -/
def DiagonalEven (n : ℕ) (f : Family) (μ : YoungDiagram) : Prop :=
  let πi := (Real.pi : ℂ) * Complex.I
  let σ := Complex.exp (((1 - (principalParity n f : ℤ) : ℤ) : ℂ) * πi)
  (∀ d : ↥μ.cells, Complex.exp ((stringWeight d : ℂ) * πi) = σ) ∨
    (f = .cover ∧ ∀ d : ↥μ.cells, Complex.exp ((stringWeight d : ℂ) * πi) = -σ)

theorem diagonalEven_iff (n : ℕ) (f : Family) (μ : YoungDiagram) :
    DiagonalEven n f μ ↔ MatchesPrincipal n f μ := by
  simp only [DiagonalEven,MatchesPrincipal,stringSign_exp,← Int.cast_neg,Int.cast_inj]

theorem diagonalEven_regular (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x)
    (hc : f ≠ .cover) (hh : f = .AH → n % 2 = 0) :
    DiagonalEven n f (diagram xs hs) ↔ ∀ x ∈ xs, x % 2 = goodBit n f :=
  (diagonalEven_iff ..).trans (lemma_2_7_regular hs hp hc hh)

theorem diagonalEven_cover (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x) (n : ℕ) :
    DiagonalEven n .cover (diagram xs hs) ↔
      ∀ x ∈ xs, ∀ y ∈ xs, x % 2 = y % 2 :=
  (diagonalEven_iff ..).trans (lemma_2_7_cover hs hp n)

end BMSZ.Counting.Roots
