import CombUnipotent.Theory.GoodIntegralOscillatorTubeInjective

/-! # The actual compact action on both grades -/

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

variable (a : R.native.K)

theorem rotates_lower (v : R.V) :
    e.lower ((rep R a.val⁻¹).val v) = e.bottom u a *ᵥ e.lower v := by
  rw [bottom,SiegelGraph.Frame.block,LinearMap.toMatrix'_mulVec]
  change _ = e.blockMap u a (e.lower v)
  apply (e.identify u).injective
  have h := LinearMap.congr_fun (e.intertwine u a) (e.identify u (e.lower v))
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] at h
  rw [h]
  apply Subtype.ext
  change (e.identify u (e.lower ((rep R a.val⁻¹).val v))).val =
    (rep R a.val⁻¹).val (e.identify u (e.lower v)).val
  rw [e.identify_lower,e.identify_lower,map_add,S_comm R.space (rep R a.val⁻¹) (a⁻¹).prop]

theorem rotates_upper (v : R.V) :
    e.upper ((rep R a.val⁻¹).val v) = (e.bottom u a)ᴴᵀ *ᵥ e.upper v := by
  have h := e.rotates_lower u a (R.space.J v)
  rw [← (rep R a.val⁻¹).prop.2,e.lower_star,e.lower_star,Matrix.mulVec_neg,neg_inj] at h
  rw [← star_star (e.upper ((rep R a.val⁻¹).val v)),h,Matrix.star_mulVec,star_star,
    Matrix.mulVec_transpose]

theorem compact_metric (v w : Vec n) :
    e.bottom u a *ᵥ v ⬝ᵥ Star.star (e.bottom u a *ᵥ w) = v ⬝ᵥ Star.star w := by
  have h := (rep R a.val⁻¹).prop.1 (e.combine 0 v) (R.space.J (e.combine 0 w))
  rw [← (rep R a.val⁻¹).prop.2,e.pairing_J,e.pairing_J,e.rotates_lower u a,
    e.rotates_lower u a,e.rotates_upper u a,e.rotates_upper u a,
    e.lower_combine,e.lower_combine,e.upper_combine,e.upper_combine,Matrix.mulVec_zero,
    zero_dotProduct] at h
  exact neg_injective (mul_left_cancel₀ Complex.I_ne_zero (by simpa only [zero_sub] using h))

theorem bottom_unitary : e.bottom u a ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (e.bottom u a)ᴴ * e.bottom u a = 1
  apply Matrix.ext
  intro i j
  have h := e.compact_metric u a (Pi.single j 1) (Pi.single i 1)
  simp only [Matrix.mulVec_single_one,single_dotProduct,one_mul,Pi.star_apply,
    Complex.star_def] at h
  unfold dotProduct at h
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
  rw [show (1 : MatrixSpace n) i j = conj ((Pi.single i 1 : Vec n) j) by
    by_cases he : i = j <;> simp [Matrix.one_apply,he,eq_comm]]
  exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans h

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
