import CombUnipotent.Theory.SiegelSymGeometryForms

/-! # Symplectic sign and the positive orthonormal frame -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

structure GradeBasis (R : ClassicalGroup) (n : ℕ) where
  sign : R.space.ε = -1
  grade : R.space.d = -1
  dim : R.space.gradingSignature.1 = n
  e : Fin n → R.V
  plus : ∀ i, R.space.S (e i) = e i
  unit : ∀ i j, R.space.h (e i) (e j) = if i = j then 1 else 0

namespace GradeBasis

theorem exists_basis (hε : R.space.ε = -1) (hd : R.space.d = -1)
    (hr : R.space.gradingSignature.1 = n) : Nonempty (GradeBasis R n) := by
  have hv : Fintype.card (Fin n) ≤ finrank ℂ (Polar.Regular.Plus R.space) := by
    change _ ≤ R.space.gradingSignature.1
    simp [hr]
  obtain ⟨e,h₀,he⟩ := Polar.Regular.choose_plus R.space hv
  exact ⟨⟨hε,hd,hr,e,fun i ↦ Polar.Regular.plus _ (h₀ i),he⟩⟩

variable (e : GradeBasis R n)

theorem negative (i : Fin n) : R.space.S (R.space.J (e.e i)) =
    -R.space.J (e.e i) := by
  have h := R.space.J_S (e.e i)
  rw [e.plus,e.grade,neg_one_smul] at h
  exact neg_eq_iff_eq_neg.mp h.symm

include e in
theorem square (v : R.V) : R.space.J (R.space.J v) = v := by
  rw [R.space.J_sq,e.sign,e.grade,neg_mul_neg,one_mul,one_smul]

theorem orthogonal (i j : Fin n) : R.space.B (e.e i) (e.e j) = 0 := by
  have h := R.space.B_S (e.e i) (e.e j)
  rw [e.plus,e.plus,e.grade,neg_one_mul] at h
  exact neg_eq_self.mp h.symm

theorem phase (i j : Fin n) :
    I * R.space.B (e.e i) (R.space.J (e.e j)) = if i = j then 1 else 0 := by
  have h := e.unit i j
  rw [ClassicalSpace.h,R.space.L_eq_phase_S,e.plus,e.grade,
    show ClassicalSpace.phase (-1) = I by norm_num [ClassicalSpace.phase]] at h
  simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul] using h

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
