import CombUnipotent.Theory.GoodIntegralOscillatorTubePlane

/-! # The determinant normalization of a compact inverse translate -/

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

def identify : Vec n ≃ₗ[ℂ] Fock.P R.space :=
  (e.frame u).basis.trans (nativeFrame u.frame.native).grade

theorem identify_lower (v : R.V) :
    (e.identify u (e.lower v)).val = v + R.space.S v := by
  let w := ((e.frame u).basis (e.lower v)).val
  have hw : e.lower w = e.lower v := e.basis_lower u _
  change w + R.space.S w = v + R.space.S v
  apply e.injective
  refine Prod.ext ?_ ?_
  · change e.upper (w + R.space.S w) = e.upper (v + R.space.S v)
    rw [map_add,map_add,e.upper_S,e.upper_S,add_neg_cancel,add_neg_cancel]
  change e.lower (w + R.space.S w) = e.lower (v + R.space.S v)
  rw [map_add,map_add,e.lower_S,e.lower_S,hw]

def blockMap (a : R.native.K) : End ℂ (Vec n) :=
  e.lower.comp ((rep R a.val⁻¹).val.toLinearMap.comp
    (u.frame.native.X.subtype.comp (e.frame u).basis.toLinearMap))

theorem intertwine (a : R.native.K) :
    (e.identify u).toLinearMap.comp
      ((e.blockMap u a).comp (e.identify u).symm.toLinearMap) =
      Fock.posK (rep R a.val⁻¹) (a⁻¹).prop := by
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := (e.identify u).surjective w
  change e.identify u (e.blockMap u a ((e.identify u).symm (e.identify u z))) = _
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  let v := ((e.frame u).basis z).val
  change (e.identify u (e.lower ((rep R a.val⁻¹).val v))).val =
    (rep R a.val⁻¹).val (v + R.space.S v)
  rw [e.identify_lower,S_comm R.space (rep R a.val⁻¹) (a⁻¹).prop,map_add]

theorem character (a : R.native.K) :
    ((e.frame u).block e.lower a.val).det = (Quat.det R a)⁻¹ := by
  change (LinearMap.toMatrix' (e.blockMap u a)).det = _
  rw [LinearMap.det_toMatrix',← LinearMap.det_conj (e.blockMap u a) (e.identify u),
    e.intertwine,Fock.posK_det (rep R a.val⁻¹) (a⁻¹).prop]
  change Quat.det R a⁻¹ = _
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul,inv_mul_cancel,map_one])

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
