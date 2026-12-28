import CombUnipotent.Theory.SiegelPrincipalWordDerivative
import CombUnipotent.Theory.SiegelPrincipalWordColumns

/-! # Trace of a diagonal generator in the initial corners -/

noncomputable section

namespace BMSZ.Theory.SiegelPrincipalWord
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator

variable {m n r N : ℕ} {b : Bool} {Q : Form (Fin m) b} {x : Fin n → ℕ}
  {i j : Fin m} {X Y Z : Mat m}

theorem single (h : r ≤ m) (i : Fin m) :
    (corner h (SiegelGenerator.unit i i)).trace = if i.val < r then 1 else 0 := by
  let e := Fin.castLEEmb h
  rw [Matrix.trace]
  change (∑ j, Matrix.single i i (1:ℂ) (e j) (e j)) = _
  simp only [Matrix.single_apply,and_self]
  by_cases hi : i.val < r
  · let k : Fin r := ⟨i.val,hi⟩
    have he (j : Fin r) : i = e j ↔ k = j := show e k = e j ↔ k = j from e.injective.eq_iff
    simp only [he,Finset.sum_ite_eq,Finset.mem_univ,ite_true,ite_eq_left hi]
  rw [ite_eq_right hi]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ hi (by rw [h]; exact j.isLt))

theorem diagonal (h : n ≤ m) (hx : Antitone x) (hb : ∀ i, x i ≤ N)
    (u : Paired Q) (i : Fin m) :
    traceSum h x N (Q.root i i) = weight x i := by
  have he : Q.root i i = SiegelGenerator.unit i i - SiegelGenerator.unit i.rev i.rev := by
    rw [← u.diagonal]
    rfl
  have ht (k : ℕ) (h : k ≤ m) : corner h (Q.root i i) =
      corner h (SiegelGenerator.unit i i) - corner h (SiegelGenerator.unit i.rev i.rev) := by
    rw [he]
    rfl
  simp only [traceSum,ht,Matrix.trace_sub,single,Finset.sum_sub_distrib,diagonalCount hx hb,
    weight]

end BMSZ.Theory.SiegelPrincipalWord
