import CombUnipotent.Theory.SiegelMinorContract
import CombUnipotent.Theory.SiegelMinorHeight

/-! # Products of the minors of the initial columns -/

noncomputable section

namespace BMSZ.Theory.SiegelMinor
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSteps
variable {ι : Type} {n N : ℕ} {x y : Fin n → ℕ} {i : Fin n}
  (g : Matrix ι ℕ ℂ) (u : ℕ → ℕ → ι)

/-- The choice of rows for each column of the diagram is independent.
Zero-height columns contribute one. -/
def word (x : Fin n → ℕ) (N : ℕ) : ℂ :=
  ∏ j ∈ Finset.range N, minor g (height x j) (u j)

def rest (x : Fin n → ℕ) (N p : ℕ) : ℂ :=
  ∏ j ∈ (Finset.range N).erase p, minor g (height x j) (u j)

theorem factor {p : ℕ} (hp : p < N) :
    word g u x N = rest g u x N p * minor g (height x p) (u p) :=
  (Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hp)).symm

theorem change {p : ℕ} (hp : p < N) (hh : ∀ j, j ≠ p → height y j = height x j)
    (v : ℕ → ι) :
    word g (Function.update u p v) y N = rest g u x N p * minor g (height y p) v := by
  rw [factor _ _ hp,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hn := (Finset.mem_erase.mp hj).1
  rw [Function.update_of_ne hn,hh j hn]

variable (hx : Antitone x) (hi : 0 < x i) (hy : Antitone (down x i)) (hb : ∀ j, x j ≤ N)

include hx hi hy hb

theorem grow :
    word g u x N = ∑ j : Fin (i.val+1), (-1:ℂ)^(j.val+i.val) * g (u (x i-1) j.val) i.val *
      word g (Function.update u (x i-1) (remove (u (x i-1)) j.val)) (down x i) N := by
  have hp : x i-1 < N := by have := hb i; omega
  rw [factor g u hp,old hx hi hy,expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [change g u hp (fun _ ↦ unchanged hi),smaller hx hi hy]
  ring

variable [Fintype ι]

theorem shrink (ho : ∀ j ≤ i.val,
    ∑ v : ι, conj (g v i.val) * g v j = if i.val = j then 1 else 0) :
    word g u (down x i) N = ∑ v : ι, conj (g v i.val) *
      word g (Function.update u (x i-1) (append (u (x i-1)) i.val v)) x N := by
  have hp : x i-1 < N := by have := hb i; omega
  rw [factor g u hp,smaller hx hi hy,contract g _ _ ho,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [change g u hp (fun _ h ↦ (unchanged hi h).symm),old hx hi hy]
  ring

end BMSZ.Theory.SiegelMinor
