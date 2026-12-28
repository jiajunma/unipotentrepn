import CombUnipotent.Theory.GoodIntegralOscillatorMotionUnitary

/-! # The unitary congruences suffice for compact polynomial stability -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open Fischer.Motion
namespace Picture
variable (D : Picture B n)

open scoped Matrix

def coords (x : R.native.K) : Matrix (Point (Fin n)) (Point (Fin n)) ℂ :=
  Matrix.of fun i j ↦ D.Z x (i,j)

def Congruences : Prop :=
  ∀ M ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ, ∃ k : R.native.K, ∀ x,
    D.coords (x*k) = Mᵀ * D.coords x * M

theorem coordinates (x : R.native.K) (M : Point (Fin n) → Point (Fin n) → ℂ)
    (i j : Point (Fin n)) : substitute (tensor M) (D.Z x) (i,j) =
      ((Matrix.of M)ᵀ * D.coords x * Matrix.of M) i j := by
  rw [substitute,Fintype.sum_prod_type]
  simp only [tensor,Matrix.mul_apply,Finset.sum_mul,
    Matrix.transpose_apply,Matrix.of_apply,coords]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem rotations (h : D.Congruences) : D.Rotations false := by
  intro H hh
  obtain ⟨A,h₀,hd,hu⟩ := exponential hh
  refine ⟨A,h₀,hd,fun t ↦ ?_⟩
  obtain ⟨k,hk⟩ := h _ (hu t)
  refine ⟨k,fun x ⟨i,j⟩ ↦ ?_⟩
  exact (congrArg (fun M ↦ M i j) (hk x)).trans (D.coordinates x _ i j).symm

theorem congruence_rows (h : D.Congruences) : D.Rows :=
  D.stable_rows (D.rotations h)

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
