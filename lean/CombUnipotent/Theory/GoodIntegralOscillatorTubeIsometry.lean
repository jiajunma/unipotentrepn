import CombUnipotent.Theory.GoodIntegralOscillatorTubeClassification

/-! # The compact skew coordinates are unitary -/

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

theorem unitary : e.Z u x ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ := by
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

theorem kernel (b : Bool) (v : Vec n)
    (hv : ∀ i, (∑ j, star b (e.Z u x i j) * v j) = 0) : v = 0 := by
  have he (w : Vec n) (hw : e.Z u x *ᵥ w = 0) : w = 0 := by
    have h := congrArg (fun y ↦ (e.Z u x)ᴴ *ᵥ y) hw
    have h₁ : (e.Z u x)ᴴ * e.Z u x = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (e.unitary u x)
    simpa only [Matrix.mulVec_mulVec,h₁,Matrix.one_mulVec,Matrix.mulVec_zero] using h
  cases b
  · exact he _ (funext hv)
  have hy : Star.star v = 0 := by
    apply he
    funext i
    have h := congrArg (conj : ℂ → ℂ) (hv i)
    simpa only [star,ite_true,map_sum,map_mul,starRingEnd_self_apply,map_zero,Matrix.mulVec,
      dotProduct,Pi.star_apply,Complex.star_def,Pi.zero_apply] using h
  exact star_eq_zero.mp hy

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
