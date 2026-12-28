import CombUnipotent.Theory.SiegelSymGeometryQuotient

/-! # Unitarity of the graph matrix -/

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

namespace GradeBasis
variable (e : GradeBasis R n)
variable (u : F.Coordinates k)

variable (x : R.native.K)

theorem isometry (v w : Vec n) :
    e.Z u x *ᵥ v ⬝ᵥ Star.star (e.Z u x *ᵥ w) = v ⬝ᵥ Star.star w := by
  have he : R.space.B (e.translate u x v) (R.space.J (e.translate u x w)) = 0 := by
    unfold translate
    rw [(rep R x.val⁻¹).prop.2,(rep R x.val⁻¹).prop.1]
    exact (nativeFrame u.frame.native).null _ (Subtype.prop _) _
      ((nativeFrame u.frame.native).stable _ (Subtype.prop _))
  rw [e.pairing_J,e.positive,e.positive,e.negative_part,e.negative_part] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left Complex.I_ne_zero)

theorem unitary : e.Z u x ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (e.Z u x)ᴴ * e.Z u x = 1
  apply Matrix.ext
  intro i j
  have h := e.isometry u x (Pi.single j 1) (Pi.single i 1)
  simp only [Matrix.mulVec_single_one,single_dotProduct,one_mul,Pi.star_apply,
    Complex.star_def] at h
  unfold dotProduct at h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  rw [show (1 : MatrixSpace n) i j = conj ((Pi.single i 1 : Vec n) j) by
    by_cases he : i = j <;> simp [Matrix.one_apply,he,eq_comm]]
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans h

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
