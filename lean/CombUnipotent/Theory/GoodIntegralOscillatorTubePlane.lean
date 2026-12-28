import CombUnipotent.Theory.GoodIntegralOscillatorTubeGram

/-! # A basis of the actual isotropic plane in positive coordinates -/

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

def onPlane : u.frame.native.X →ₗ[ℂ] Vec n :=
  e.lower.comp u.frame.native.X.subtype

theorem negative_of_lower {v : R.V} (h : e.lower v = 0) : R.space.S v = -v := by
  apply e.injective
  refine Prod.ext ?_ ?_
  · exact (e.upper_S v).trans (map_neg _ _).symm
  change e.lower (R.space.S v) = e.lower (-v)
  rw [e.lower_S,map_neg,h,neg_zero]

theorem plane_injective : Function.Injective (e.onPlane u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply (nativeFrame u.frame.native).grade.injective
  apply Subtype.ext
  change v.val + R.space.S v.val = 0 + R.space.S 0
  rw [e.negative_of_lower (v := v.val) hv,add_neg_cancel,map_zero,add_zero]

theorem plane_bijective : Function.Bijective (e.onPlane u) := by
  have he : finrank ℂ u.frame.native.X = finrank ℂ (Vec n) := by
    have hd : finrank ℂ u.frame.native.X = 2*n :=
      (nativeFrame u.frame.native).grade.finrank_eq.trans e.dim
    rw [hd]
    simp [Vec,Skew.Point,Nat.mul_comm]
  exact ⟨e.plane_injective u,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp (e.plane_injective u)⟩

def coordinates : u.frame.native.X ≃ₗ[ℂ] Vec n :=
  LinearEquiv.ofBijective _ (e.plane_bijective u)

def frame : SiegelGraph.Frame u (Point (Fin n)) where
  basis := (e.coordinates u).symm
  top := e.upper
  bottom := e.lower

theorem basis_lower (v : Vec n) : e.lower ((e.frame u).basis v).val = v :=
  (e.coordinates u).apply_symm_apply v

def standard : Standard (e.frame u) where
  scale := -I
  phase := I
  form := e.pairing
  dual := e.pairing_J
  grade v := ⟨e.upper_S v,e.lower_S v⟩

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
