import CombUnipotent.Analysis.NativeRallisDilationSquares
import CombUnipotent.Analysis.NativeRallisDilationStabilizer

/-! # A compact-finite function vanishing exactly on the stabilizer -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open OscillatorChoice.Rallis
open Tube (FiniteFunction)

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

def defect (x : R.native.K) : ℝ :=
  square (top e x.val * bottom e x.val⁻¹) + square (bottom e x.val * bottom e x.val⁻¹)

theorem defect_nonneg (x : R.native.K) : 0 ≤ defect e x :=
  add_nonneg (square_nonneg _) (square_nonneg _)

theorem defect_fixed (m : wall u) (x : R.native.K) :
    defect e (m.val*x) = defect e x := by
  unfold defect top
  rw [reversed, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cancel]
  unfold bottom
  rw [cancel]

theorem defect_finite : FiniteFunction (fun x ↦ (defect e x : ℂ)) := by
  simp only [defect, Complex.ofReal_add]
  have ht : ∀ i j, FiniteFunction (fun x : R.native.K ↦ top e x.val i j) :=
    entries e (graph e).top
  have hb : ∀ i j, FiniteFunction (fun x : R.native.K ↦ bottom e x.val i j) :=
    entries e (graph e).bottom
  let w := fun x : R.native.K ↦ bottom e x.val⁻¹
  have hf (M : R.native.K → Matrix ι ι ℂ)
      (h : ∀ i j, FiniteFunction fun x ↦ M x i j) :
      FiniteFunction fun x ↦ (square (M x * w x) : ℂ) :=
    square_finite (M := fun x ↦ M x * w x)
      (product_finite (M := M) (N := w) h (reverse_finite e))
  exact (hf _ ht).add (hf _ hb)

theorem defect_cont : Continuous (defect e) := (defect_finite e).cont.re

theorem defect_zero (x : R.native.K) : defect e x = 0 ↔ x.val ∈ u.frame.native.large := by
  unfold defect
  rw [add_eq_zero_iff_of_nonneg (square_nonneg _) (square_nonneg _),square_zero,square_zero,
    ← inv_mem_iff,← bottom_zero e]
  constructor
  · rintro ⟨ht,hb⟩
    have h := congrArg (· * bottom e x.val⁻¹) (left_inverse e x)
    rw [add_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,ht,hb,mul_zero,mul_zero,
      smul_zero,zero_add,one_mul] at h
    exact h.symm
  intro h
  rw [h,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
