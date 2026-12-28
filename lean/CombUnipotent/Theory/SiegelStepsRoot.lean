import CombUnipotent.Theory.SiegelStepsLines

/-! # The connected compact types and their immediately smaller neighbours -/

noncomputable section

namespace BMSZ.Theory.SiegelSteps
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelResidual
open GoodIntegral.OscillatorChoice.Rallis

variable {R : ClassicalGroup} {L : Sections R} {M N V W : Submodule ℂ L.X}

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

open SiegelBarrier
variable {χ : R.native.K →* ℂ}

variable {n : ℕ} {b : Bool} {x : Fin n → ℕ}

def down (x : Fin n → ℕ) (i : Fin n) := Function.update x i (x i - 1)

/-- With zero-based indices this is the upward coefficient from
$x-e_i$ to $x$, after removal of a nonzero common factor. -/
def returnRate (x : Fin n → ℕ) (i : Fin n) : ℤ := x i + (n:ℤ) - i.val - 1

/-- The reverse coefficient for the quaternionic row ($b$ true) and
the split orthogonal rows ($b$ false). -/
def lowerRate (b : Bool) (x : Fin n → ℕ) (i : Fin n) : ℤ :=
  if b then returnRate x i + 1 else -returnRate x i

theorem rates (b : Bool) {i : Fin n} (hi : 0 < x i) :
    lowerRate b x i ≠ 0 ∧ returnRate x i ≠ 0 := by
  cases b <;> simp only [lowerRate,returnRate,Bool.false_eq_true,↓reduceIte] <;> omega

theorem decrease (hx : Antitone x) (h : x ≠ 0) :
    ∃ i, 0 < x i ∧ Antitone (down x i) ∧ (∑ j, down x i j) < ∑ j, x j := by
  let I := Finset.univ.filter fun i ↦ 0 < x i
  have hn : I.Nonempty := by
    by_contra h'
    apply h
    funext i
    exact Nat.eq_zero_of_not_pos fun e ↦
      h' ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  let i := I.max' hn
  have hi : 0 < x i := (Finset.mem_filter.mp (Finset.max'_mem I hn)).2
  have he : down x i i = x i - 1 := Function.update_self _ _ _
  have hs (j) (hj : j ≠ i) : down x i j = x j := Function.update_of_ne hj _ _
  have hl (j) : down x i j ≤ x j := by
    by_cases e : j = i
    · subst j; omega
    rw [hs j e]
  refine ⟨i,hi,?_,Finset.sum_lt_sum (fun j _ ↦ hl j) ⟨i,Finset.mem_univ _,by omega⟩⟩
  intro j k hjk
  by_cases e : j = i
  · subst j
    rcases hjk.eq_or_lt with h'|h'
    · rw [h']
    have hu : ¬ 0 < x k := fun ht ↦ h'.not_ge
      (Finset.le_max' I k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))
    rw [hs k h'.ne']
    omega
  rw [hs j e]
  exact (hl k).trans (hx hjk)

structure Local (L : Sections R) (χ : R.native.K →* ℂ) (n : ℕ) (b : Bool) where
  label : (Fin n → ℕ) → Submodule ℂ L.X → Prop
  classify : ∀ V, TypeOf L χ V → ∃ x, Antitone x ∧ label x V
  constant : ∀ V, label 0 V → ∀ v ∈ V, ∀ k : R.native.K, χ k = 1 → L.τ k.val v = v
  lower : ∀ x, Antitone x → ∀ i, 0 < x i → Antitone (down x i) →
    ∀ V, TypeOf L χ V → label x V → ∃ W, TypeOf L χ W ∧ label (down x i) W ∧
      Coefficient L V W (lowerRate b x i) ∧ Coefficient L W V (returnRate x i)

end BMSZ.Theory.SiegelSteps
