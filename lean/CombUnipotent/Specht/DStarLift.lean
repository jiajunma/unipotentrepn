import CombUnipotent.Specht.DStarBlock

/-! # The very even exception follows from the two actual inductions -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open DualPart DualPart.Weyl Pieri Orbit

abbrev dPartition (μ : YoungDiagram) := Source.part (Bad.half μ true)

variable {xs : DualPart} {n : ℕ}
  (p : Nat.Partition n) (i : Branch)

abbrev DInduced (xs : DualPart) :=
  Σ w : Selected xs .D, Σ k : Sizes (.across false) .absent,
    Fin (D_test p i k.1 k.2.1 (L xs .D w.val) (R xs .D w.val))

abbrev DStarTerms (xs : DualPart) (z : Signs) :=
  {x : DInduced p i xs // signStarD x.2.1 = z}

variable (h : DualOrbit xs (root .Dstar))

theorem D_zero_iff (h : OrbitInput xs .D) (w : Selected xs .D) :
    (L xs .D w.val).card + (R xs .D w.val).card = 0 ↔ xs = [] := by
  have hd := shapes_dimension h w.prop
  change 2 * ((L xs .D w.val).card + (R xs .D w.val).card) + 0 = xs.sum at hd
  cases xs with
  | nil => simp only [List.sum_nil] at hd; exact ⟨fun _ ↦ rfl,fun _ ↦ by omega⟩
  | cons x l =>
    have ht : 0 < x := h.head_pos
    rw [List.sum_cons] at hd
    simp only [List.cons_ne_nil,iff_false]
    omega

theorem D_exception (w : Selected (good xs .Dstar) .D) :
    branchFactor (Bad.half (badDiagram h) true).card i
      ((L (good xs .Dstar) .D w.val).card + (R (good xs .Dstar) .D w.val).card) =
      if Exceptional xs .Dstar → i = .I then 1 else 0 := by
  unfold branchFactor
  refine if_congr ?_ rfl rfl
  rw [ne_eq,D_zero_iff (show OrbitInput (good xs .Dstar) .D from h.good) w,Exceptional]
  have he := h.dimension
  change (good xs .Dstar).sum + 2 * nb xs .Dstar = xs.sum at he
  have ht : 2 * (Bad.half (badDiagram h) true).card = nb xs .Dstar :=
    (Bad.label_Dstar h).2.1
  by_cases hg : good xs .Dstar = []
  · rw [hg,List.sum_nil] at he
    have hz : (Bad.half (badDiagram h) true).card = 0 ↔ xs = [] := by
      cases xs with
      | nil => rw [List.sum_nil] at he; exact ⟨fun _ ↦ rfl,fun _ ↦ by omega⟩
      | cons x l =>
        have hh : 0 < x := h.positive x (by simp)
        rw [List.sum_cons] at he
        simp only [List.cons_ne_nil,iff_false]
        omega
    rw [hz]
    tauto
  · tauto

def dInducedEquiv (hi : Exceptional xs .Dstar → i = .I) :
    DInduced (dPartition (badDiagram h)) i (good xs .Dstar) ≃ Orthogonal (good xs .Dstar) :=
  Equiv.sigmaCongrRight fun w ↦ Equiv.sigmaCongrRight fun k ↦ finCongr (by
    rw [D_test_eq,D_exception i h w,ite_eq_left hi,one_mul]
    rfl)

def dStarEquiv (hi : Exceptional xs .Dstar → i = .I) (z : Signs) :
    DStarTerms (dPartition (badDiagram h)) i (good xs .Dstar) z ≃
      GoodTerms (good xs .Dstar) .Dstar z :=
  (dInducedEquiv i h hi).subtypeEquiv fun _ ↦ Iff.rfl

theorem dStarEmpty (hi : ¬(Exceptional xs .Dstar → i = .I)) (z : Signs) :
    IsEmpty (DStarTerms (dPartition (badDiagram h)) i (good xs .Dstar) z) := by
  constructor
  rintro ⟨⟨w,k,u⟩,_⟩
  have hu := Nat.zero_lt_of_lt u.isLt
  rw [D_test_eq,D_exception i h w,ite_eq_right hi,zero_mul] at hu
  exact (lt_irrefl 0) hu

end BMSZ.Counting.Wreath
