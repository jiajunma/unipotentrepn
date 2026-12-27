import CombUnipotent.Analysis.IntegralTenNeutral

/-! # The change in complex rank and the Przebinda coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

namespace Neutral
open RootDensity

variable {s a : Signature} {x : ℕ} {xs : DualPart}

/-- The dimension of the defining representation relative to the dual partition. -/
def size (k : Kind) (n m : ℕ) : Prop :=
  match k with
  | .B => n = m+1 ∧ n%2 = 1
  | .M | .D | .Dstar => n = m ∧ n%2 = 0
  | .C | .Cstar => n+1 = m ∧ n%2 = 0

theorem size_of_shift {m : ℕ} (hs : (s.dim : ℝ) = m + s.kind.shift) :
    size s.kind s.dim m := by
  have he := s.valid
  cases hk : s.kind <;> rw [hk] at he hs <;>
    simp only [Valid,Kind.shift] at he hs
  · exact ⟨by exact_mod_cast hs,he⟩
  · have hh : (s.dim : ℝ)+1 = m := by linarith
    exact ⟨by exact_mod_cast hh,by unfold Signature.dim; omega⟩
  · rw [add_zero] at hs
    exact ⟨by exact_mod_cast hs,he⟩
  · rw [add_zero] at hs
    exact ⟨by exact_mod_cast hs,by unfold Signature.dim; omega⟩
  · have hh : (s.dim : ℝ)+1 = m := by linarith
    exact ⟨by exact_mod_cast hh,by unfold Signature.dim; omega⟩
  · rw [add_zero] at hs
    exact ⟨by exact_mod_cast hs,by unfold Signature.dim; omega⟩

theorem rank_eq {k : Kind} {m n : ℕ} (h : size k n m) : n/2 = m/2 := by
  cases k <;> simp only [size] at h <;> omega

/-- The complex rank is half the defining dimension rounded down. -/
def jump (s a : Signature) := s.dim / 2 - a.dim / 2

/-- Twice the coordinate in (1.17), at position rank(a)+1+i. -/
def entry (k : Kind) (n m i : ℕ) : ℤ :=
  match k with
  | .B | .D | .Dstar => (n : ℤ) - 2*((m/2 : ℕ) + 1 + (i : ℤ))
  | .C | .M | .Cstar => (n : ℤ) - m - 2*i

def tail (s a : Signature) : List ℤ :=
  (List.range (jump s a)).map (entry s.kind s.dim a.dim)

structure Delete (s a : Signature) (x : ℕ) (xs : DualPart) : Prop where
  dual : a.kind = s.kind.dual
  pos : 0 < x
  top : size s.kind s.dim (x+xs.sum)
  once : size a.kind a.dim xs.sum

theorem Delete.of_dimensions (hd : a.kind = s.kind.dual) (hx : 0 < x)
    (hs : (s.dim : ℝ) = ((x :: xs).sum : ℝ) + s.kind.shift)
    (ha : (a.dim : ℝ) = (xs.sum : ℝ) + a.kind.shift) : Delete s a x xs :=
  ⟨hd,hx,size_of_shift hs,size_of_shift ha⟩

variable (h : Delete s a x xs)

include h

theorem Delete.rank : a.dim/2 ≤ s.dim/2 := by
  rw [rank_eq h.top,rank_eq h.once]
  omega

theorem Delete.entry_eq (i : ℕ) :
    entry s.kind s.dim a.dim i = (x : ℤ)-1-2*i := by
  have ht := h.top
  have ha := h.once
  rw [h.dual] at ha
  cases hk : s.kind <;> rw [hk] at ht ha <;>
    simp only [size,Kind.dual,entry] at ht ha ⊢ <;> omega

theorem Delete.jump_eq :
    x/2 ≤ jump s a ∧ jump s a ≤ x/2 + x%2 ∧
    zeros (x :: xs) = zeros xs + (jump s a - x/2) := by
  have := length_le xs
  simp only [zeros,jump,rank_eq h.top,rank_eq h.once,positives_cons,
    List.sum_cons,List.length_append,row_length]
  omega

end Neutral

end InductionStep

end BMSZ.Analysis.SectionTen
