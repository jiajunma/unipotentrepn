import CombUnipotent.Theory.GoodIntegralOscillatorTubeEvaluate

/-! # Off-diagonal skew blocks and their graph velocities -/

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
open Fischer.Variation
open Analysis.OpenCell.Compact
open Complex (I)
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open scoped Matrix
open SiegelLength (plane)
open SiegelGraph (Tangent)

def root (i : Fin n) (c : ℂ) : Matrix (Point (Fin n)) (Point (Fin n)) ℂ :=
  Matrix.single (i,false) (i,true) c - Matrix.single (i,true) (i,false) c

variable (x : R.native.K) (i : Fin n) (c : ℂ)

theorem trace :
    (root i c * D.coords x).trace = -2 * (c * D.Z x (Skew.diagonal i)) := by
  simp only [root,sub_mul,Matrix.trace_sub,Matrix.trace_single_mul,smul_eq_mul,
    coords,Matrix.of_apply,Skew.diagonal]
  rw [D.skew x (i,true) (i,false)]
  ring

theorem sandwich (r t s w : Point (Fin n)) :
    (D.coords x * (Matrix.single s w c * D.coords x)) r t = D.Z x (r,s) * (c * D.Z x (w,t)) := by
  simp [coords,Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,Finset.sum_ite_irrel]

theorem shift (r t : Point (Fin n)) :
    (-root i (conj c) + D.coords x * (-(root i c * D.coords x))) r t =
      graph i (D.Z x) c (r,t) := by
  rw [root,root,sub_mul,mul_neg,mul_sub,Matrix.add_apply,Matrix.neg_apply,
    Matrix.neg_apply,Matrix.sub_apply,Matrix.sub_apply,D.sandwich,D.sandwich]
  simp only [graph,negative,basic,Variation.cross,Matrix.single_apply]
  rw [D.skew x r (i,false),D.skew x r (i,true)]
  simp only [eq_comm (a := r),eq_comm (a := t)]
  split_ifs <;> ring

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
