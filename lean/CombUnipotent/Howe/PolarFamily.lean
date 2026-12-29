import CombUnipotent.Howe.PolarTwo
import CombUnipotent.CountingProof.QuaternionicFixed

/-!
# An actual extended painting for every pair of quaternionic signatures

For any r, s, t take the odd rows 2(r+s+t)+1 and 2(r+s)+1. The
predecessor is the indicated one-column C* painting. Lift it by the
inverse of the D* descent equivalence on extended paintings.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate

open Symplectic.Two
open DualPart _root_.Quaternionic

namespace PolarFamily

variable (r s t : ℕ)

abbrev rows : DualPart := [2*(r+s+t)+1,2*(r+s)+1]

theorem orbit : OrbitInput (rows r s t) .D := by
  refine ⟨?_,?_,?_,by simp,by simp [rows]⟩
  · apply List.Pairwise.sortedGE
    simp [rows]
  · simp [rows]
  intro x hx _
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl <;> simp [oddRows]

def column : CStar (heights [2*(r+s)+1]).a (heights [2*(r+s)+1]).b where
  t _ := s
  lo i := by
    change Fin 1 at i
    fin_cases i
    exact Nat.zero_le _
  hi i := by
    change Fin 1 at i
    fin_cases i
    change s ≤ (2*(r+s)+1)/2
    omega
  s_strip i j h := by
    exact (ne_of_lt h (Subsingleton.elim (α := Fin 1) i j)).elim
  r_strip i j h := by
    exact (ne_of_lt h (Subsingleton.elim (α := Fin 1) i j)).elim

theorem column_sign : (column r s).sign = (2*r,2*s) := by
  unfold CStar.sign CStar.p CStar.q
  change (∑ i : Fin 1, _, ∑ i : Fin 1, _) = _
  rw [Fin.sum_univ_one,Fin.sum_univ_one]
  change (2*0 + 2*((2*(r+s)+1)/2 - s),2*0 + 2*(s-0)) = _
  congr 1 <;> omega

def point : Paint (rows r s t) :=
  .orth (orbit r s t) ((descendExtD (orbit r s t)).symm
    ((reduceC (orbit r s t).tail).symm (column r s)))

theorem target : (point r s t).kind = .Dstar := rfl

theorem source : (point r s t).tail.kind = .Cstar := rfl

theorem source_sign : (point r s t).tail.sign = (2*r,2*s) := by
  let h := orbit r s t
  let a := (reduceC h.tail).symm (column r s)
  change (descendExtD h ((descendExtD h).symm a)).2.sign = _
  rw [Equiv.apply_symm_apply,← reduceC_sign h.tail]
  exact (congrArg CStar.sign ((reduceC h.tail).apply_symm_apply _)).trans (column_sign r s)

end PolarFamily
end BMSZ.Howe.SmoothTower
