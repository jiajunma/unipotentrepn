import CombUnipotent.Specht.DoubleStrings
import CombUnipotent.CountingProof.AParity

/-! # The lattice cosets of (6.16) directly from the two sets of rows -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Analysis (Kind)
open Orbit TypeA Diagonal

inductive Family where
  | AR | AH | A | cover | classical (s : Kind)
  deriving DecidableEq

/-- The parity of a good row is the parity of a doubled bad coordinate. -/
def goodBit (n : ℕ) : Family → ℕ
  | .AR | .A => n % 2
  | .AH => 0
  | .cover => (n + 1) % 2
  | .classical s => (DualPart.oddRows (root s)).toNat

theorem bit_lt (n : ℕ) (f : Family) : goodBit n f < 2 := by
  cases f with
  | classical s => cases s <;> simp [goodBit,DualPart.oddRows,root]
  | _ => simp only [goodBit]; omega

theorem integral_bad (n : ℕ) (f : Family) :
    goodBit n f = 0 ↔
      ((f = .AR ∨ f = .A) ∧ n%2 = 0) ∨ (f = .cover ∧ n%2 = 1) ∨
      f = .AH ∨ f = .classical .B ∨ f = .classical .M := by
  cases f with
  | classical s => cases s <;> simp [goodBit,DualPart.oddRows,root]
  | cover => simp [goodBit]; omega
  | _ => simp [goodBit]

def Coset (p : ℕ) (x : I → ℤ) : Prop := ∀ i, x i % 2 = p

theorem coset_iff {p : ℕ} (hp : p < 2) (x : I → ℤ) :
    Coset p x ↔ ∃ y : I → ℤ, ∀ i, x i = p + 2 * y i := by
  constructor
  · intro h
    exact ⟨fun i ↦ x i / 2,fun i ↦ by dsimp only; have := h i; omega⟩
  · rintro ⟨y,h⟩ i
    have := h i
    omega

theorem string_coset {μ : YoungDiagram} {p : ℕ} (hp : p < 2)
    (h : ∀ j, μ.colLen j ≠ 0 → μ.colLen j % 2 = p) :
    Coset (1-p) (stringWeight (μ := μ)) := by
  intro d
  have hd : d.val.1 < μ.colLen d.val.2 := YoungDiagram.mem_iff_lt_colLen.mp d.prop
  have := h d.val.2 (by omega)
  rw [stringWeight]
  omega

theorem coset_rows {xs : DualPart} {p : ℕ} (hs : xs.SortedGE) (hp : p < 2)
    (h : ∀ k ∈ xs, k % 2 = p) :
    Coset (1-p) (stringWeight (μ := diagram xs hs)) := by
  apply string_coset hp
  intro j hj
  rw [column_diagram,List.getD_eq_getElem?_getD] at *
  by_cases he : j < xs.length
  · simpa [List.getElem?_eq_getElem he] using h xs[j] (List.getElem_mem he)
  simp [List.getElem?_eq_none (le_of_not_gt he)] at hj

/-- The two cosets before discarding opposite weights. This also applies
to a unitary cover of odd rank, before the relevance test. -/
theorem eq_6_16 {xs : DualPart} (hs : xs.SortedGE) (n : ℕ) (f : Family) :
    let p := goodBit n f
    Coset p (stringWeight (μ := diagram (other xs p) (other_sorted hs p))) ∧
    Coset (1-p) (stringWeight (μ := diagram (parityRows xs p) (parityRows_sorted hs p))) := by
  let p := goodBit n f
  have hp : p < 2 := bit_lt n f
  have hb (k) (hk : k ∈ other xs p) : k%2 = 1-p := by
    have hn : k%2 ≠ p := by simpa using (List.mem_filter.mp hk).2
    omega
  have h := coset_rows (other_sorted hs p) (by omega) hb
  rw [show 1-(1-p) = p by omega] at h
  exact ⟨h,coset_rows (parityRows_sorted hs p) hp fun _ hk ↦ (mem_parityRows.mp hk).2⟩

theorem Coset.select {p : ℕ} {x : I → ℤ} (h : Coset p x) (d : J → I) (e : J → Bool) :
    Coset p (fun j ↦ if e j then -x (d j) else x (d j)) := by
  intro j
  have := h (d j)
  dsimp only
  split <;> omega

theorem even_total (xs : DualPart) (h : ∀ k ∈ xs, k % 2 = 0) :
    xs.sum % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    omega

theorem split_sum (xs : DualPart) (p : ℕ) :
    (parityRows xs p).sum + (other xs p).sum = xs.sum := by
  rw [← List.sum_append]
  exact (List.filter_append_perm (fun k ↦ k%2 == p) xs).sum_eq

/-- Odd rank of the cover is excluded by (6.17) itself, before using Lemma 7.6. -/
theorem odd_cover (xs : DualPart) (h : xs.sum % 2 = 1) :
    (other xs (goodBit xs.sum .cover)).sum % 2 = 1 := by
  have hp : goodBit xs.sum .cover = 0 := by simp [goodBit,h,Nat.add_mod]
  rw [hp]
  have := even_total (parityRows xs 0) fun _ hk ↦ (mem_parityRows.mp hk).2
  have := split_sum xs 0
  omega

/-- When n is odd, the even strings of GL(n,R) must retain their original
designation as bad. Their parity would be good at the smaller rank. -/
theorem real_odd (xs : DualPart) (h : xs.sum % 2 = 1) :
    let b := other xs (goodBit xs.sum .AR)
    b.sum % 2 = 0 ∧ ∀ k ∈ b, k % 2 = goodBit b.sum .AR := by
  let b := other xs (goodBit xs.sum .AR)
  have hb (k) (hk : k ∈ b) : k%2 = 0 := by
    have hn : k%2 ≠ goodBit xs.sum .AR := by simpa using (List.mem_filter.mp hk).2
    simp [goodBit,h] at hn
    omega
  have hs := even_total _ hb
  exact ⟨hs,fun k hk ↦ (hb _ hk).trans hs.symm⟩

theorem two_edges :
    other [2,1] (goodBit 3 .AR) = [2] ∧ goodBit 2 .AR = 0 ∧
    other [1] (goodBit 1 .cover) = [1] ∧ goodBit 1 .cover = 0 := by decide

end BMSZ.Counting.Roots
