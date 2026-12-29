import CombUnipotent.Analysis.IntegralTenOrigin
import CombUnipotent.CountingProof.FixedCount
import CombUnipotent.MYD.MultiplicityIntegral

/-! # The actual extended paintings and the fibres of (4.22) -/

noncomputable section
namespace BMSZ.Homogeneous
open Orbit Orbit.MYD _root_.ILS Analysis.SectionTen
open InductionStep _root_.ACResult _root_.Quaternionic DualPart
open scoped Classical

variable {xs : DualPart} {x : ℕ} {γ : RootType} {τ : PBP} {w : PPSet} {b : Analysis.Kind}

/-- Use the same normalization of the two type B labels as in counting. -/
def paintShape (p : Paint xs) : DualPart := bvCols xs (Counting.root p.kind)

theorem ordinary_shape (xs : DualPart) (γ : RootType) :
    bvCols xs (Counting.root (ordinary γ)) = bvCols xs γ := by
  cases γ <;> rfl

theorem ordinary_input (h : OrbitInput xs γ) :
    OrbitInput xs (Counting.root (ordinary γ)) := by
  cases γ <;> try exact h
  exact ⟨h.sorted,h.positive,h.parity,by simp [Counting.root,ordinary],by simp [Counting.root,ordinary]⟩

theorem paint_input (p : Paint xs) : OrbitInput xs (Counting.root p.kind) := by
  cases p with
  | plain _ _ h _ => exact ordinary_input h
  | symp h _ | orth h _ => exact h

theorem paint_partition (p : Paint xs) :
    Partition (BMSZ.Orbit.orthogonal p.kind) (paintShape p) := by
  have ht := partition_bv (paint_input p)
  have he : BMSZ.Orbit.orthogonal (ordinary (Counting.root p.kind)) =
      BMSZ.Orbit.orthogonal p.kind := by cases p.kind <;> rfl
  rw [he] at ht
  exact ht

theorem paint_fibre (p : Paint xs) : p.cycle ∈ fibreSpan p.kind (paintShape p) p.sign := by
  cases p with
  | plain τ w h ht =>
    rw [paintShape,Paint.kind,ordinary_shape]
    exact Ordinary.cycle_member h ht
  | symp h t =>
    have he := (fixed_C h).valid t
    rw [Paint.cycle,markedC_eq,putMarks_basis]
    apply fibreSpan_mem
    exact ⟨_,positive_typed he.1,by rw [positive_unmark]; exact he.2,
      by rw [positive_unmark]; exact (fixed_C h).signature t,rfl⟩
  | orth h t =>
    have he := (fixed_D h).valid t
    rw [Paint.cycle,markedD_eq,putMarks_basis]
    apply fibreSpan_mem
    exact ⟨_,positive_typed he.1,by rw [positive_unmark]; exact he.2,
      by rw [positive_unmark]; exact (fixed_D h).signature t,rfl⟩

theorem paint_ne (p : Paint xs) : p.cycle ≠ 0 := by
  cases p with
  | plain τ w h ht => exact (DualPart.prop_4_10 h ht).1
  | symp h t =>
    rw [Paint.cycle,markedC_eq,putMarks_basis,MYD.generator,Finsupp.single_ne_zero]
    exact one_ne_zero
  | orth h t =>
    rw [Paint.cycle,markedD_eq,putMarks_basis,MYD.generator,Finsupp.single_ne_zero]
    exact one_ne_zero

theorem paint_multiplicity (p : Paint xs) : MYD.MultiplicityFree p.cycle := by
  cases p with
  | plain τ w _ _ => exact MYD.MultiplicityFree.realize (τ.cycle_multiplicity w)
  | symp h t =>
    rw [Paint.cycle,markedC_eq,putMarks_basis]
    exact MYD.MultiplicityFree.generator _
  | orth h t =>
    rw [Paint.cycle,markedD_eq,putMarks_basis]
    exact MYD.MultiplicityFree.generator _

end BMSZ.Homogeneous
