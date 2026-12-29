import CombUnipotent.Analysis.NativeRallisBoundarySupport

/-! # The two rank cutoffs for the smaller quaternionic lifts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical Fibres

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type} (Z : F.Residue I)
  (h : Setup s xs q) (hc : s = .Cstar) (i : Cases s xs)

/-- Intermediate rank cutoff on the smaller space of dimension k − 2. -/
def middle (xs : DualPart) : DualPart := (first xs - 2) :: xs.tail

/-- Successive upper bounds are the sums of the remaining columns.
There is no assertion that the entries are decreasing. -/
def outer (xs : DualPart) : DualPart := (first xs + 2) :: middle xs

include h hc in
theorem descent : q.1 + q.2 = xs.tail.sum ∧
    DualPart.momentDescent xs (q.1+q.2) = xs.tail ∧
    kappa s xs.sum (q.1+q.2) = first xs := by
  have hq : quaternionic s := by rw [hc]; rfl
  have he := h.good.naive (.inr hq)
  exact ⟨he,by rw [DualPart.momentDescent,he,Nat.sub_self,DualPart.addFirst_zero],
    by rw [h.good.kappa_eq,ite_eq_left hq]⟩

include h hc in
theorem spare : 2 ≤ first xs := by
  have hu : q.1 = q.2 := by
    have hq := h.src
    rw [hc] at hq
    exact hq
  have hq : quaternionic s := by rw [hc]; rfl
  have hk := h.good.kappa_pos h.part.sorted h.size
  have he := Orbit.kappa_even (n := q.1 + q.2) hq (h.star_even hq) (by omega)
  rw [(descent h hc).2.2] at hk he
  omega

include h hc i in
theorem sizes (j : I) :
    2 ≤ first xs ∧
    U.sig.dim - (Z.H j).sig.dim = first xs + 2 ∧
      (Z.H j).sig.dim - A.sig.dim = first xs - 2 := by
  obtain ⟨ha,_,hk⟩ := descent h hc
  have hA := dimension A F.source
  have hm := Z.size j
  have hp := FamilyBounds.Lower.room Z h hc i j
  have hu := doubled_dimension h F.final
  rw [h.good.doubled_size h.part h.size,hk,U.rank] at hu
  rw [A.rank] at hA
  rw [sum_split xs] at hm
  omega

include h hc in
theorem doubled_tails (n : ℕ) :
    ((doubledOrbit s xs (q.1+q.2)).drop n).sum =
      ((first xs :: first xs :: xs.tail).drop n).sum := by
  rw [h.good.doubled_formula h.part,hc]
  change ((first xs :: first xs :: second xs :: xs.tail.tail).drop n).sum = _
  have e (j : ℕ) := padded (first xs :: xs.tail) j
  simp only [first_cons,second_cons,first_tail,List.tail_cons] at e
  cases n with
  | zero =>
    have h0 := e 0
    simp only [List.drop_zero,List.sum_cons] at h0 ⊢
    rw [← h0]
  | succ n => exact (e n).symm

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
