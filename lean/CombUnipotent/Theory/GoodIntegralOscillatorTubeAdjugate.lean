import CombUnipotent.Theory.GoodIntegralOscillatorTubeAlgebra

/-! # Clearing the denominator of conjugate compact entries -/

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
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
open MvPolynomial
open Pf
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

variable (u)

theorem polynomial_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : R.native.K → Matrix ι ι ℂ} (hm : ∀ i j, (fun x ↦ M x i j) ∈ e.algebra u) :
    (fun x ↦ (M x).det) ∈ e.algebra u := by
  simp only [Matrix.det_apply']
  have he (σ : Equiv.Perm ι) :
      (fun x ↦ ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, M x (σ i) i) ∈ e.algebra u := by
    have h := (e.algebra u).prod_mem (t := Finset.univ)
      (f := fun i x ↦ M x (σ i) i) (fun i _ ↦ hm _ _)
    simp only [Finset.prod_fn] at h
    exact (e.algebra u).mul_mem (e.constant u _) h
  simpa only [Finset.sum_fn] using
    (e.algebra u).sum_mem (t := Finset.univ) (fun σ _ ↦ he σ)

theorem polynomial_adjugate (i j : Point (Fin n)) :
    (fun x ↦ (e.Z u x).adjugate i j) ∈ e.algebra u := by
  simp only [Matrix.adjugate_apply]
  apply e.polynomial_det u (M := fun x ↦ (e.Z u x).updateRow j (Pi.single i 1))
  intro r t
  by_cases h : r = j
  · simp only [Matrix.updateRow_apply,ite_eq_left h]
    exact e.constant u _
  simp only [Matrix.updateRow_apply,ite_eq_right h]
  exact e.entries_polynomial u _ _

theorem graph_det (x : R.native.K) :
    (e.Z u x).det = Quat.det R x ^ 2 * (e.Z u 1).det := by
  have h := e.rotated u x 1
  rw [one_mul] at h
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,e.det_rotation]
  ring

theorem graph_adjugate (x : R.native.K) :
    (e.Z u x).adjugate = (e.Z u x).det • (e.Z u x)ᴴ := by
  have hu : (e.Z u x)ᴴ * e.Z u x = 1 := Matrix.mem_unitaryGroup_iff'.mp (e.unitary u x)
  calc
    _ = (e.Z u x)ᴴ * e.Z u x * (e.Z u x).adjugate := by rw [hu,one_mul]
    _ = _ := by rw [mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one]

theorem graph_det_ne (x : R.native.K) : (e.Z u x).det ≠ 0 := by
  have h : (e.Z u x)ᴴ * e.Z u x = 1 := Matrix.mem_unitaryGroup_iff'.mp (e.unitary u x)
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at he
  exact right_ne_zero_of_mul_eq_one he

theorem conjugate_entries (i j : Point (Fin n)) :
    (fun x ↦ Quat.det R x ^ 2 * conj (e.Z u x i j)) ∈ e.algebra u := by
  let d := (e.Z u 1).det
  have hd : d ≠ 0 := e.graph_det_ne u 1
  have he : (fun x ↦ Quat.det R x ^ 2 * conj (e.Z u x i j)) =
      (fun _ ↦ d⁻¹) * (fun x ↦ (e.Z u x).adjugate j i) := by
    funext x
    rw [Pi.mul_apply,e.graph_adjugate,Matrix.smul_apply,Matrix.conjTranspose_apply,
      Complex.star_def,smul_eq_mul,e.graph_det]
    change _ = d⁻¹ * (_ * d * _)
    rw [mul_comm _ d,mul_assoc,← mul_assoc,inv_mul_cancel₀ hd,one_mul]
  rw [he]
  exact (e.algebra u).mul_mem (e.constant u _) (e.polynomial_adjugate u j i)

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
