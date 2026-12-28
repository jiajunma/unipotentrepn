import CombUnipotent.Theory.WavefrontGermAction

/-! # The modular character on the common central kernel -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Induction Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

def coverModulus : LeviCover u →* ℝ where
  toFun := modulus u
  map_one' := by simp [modulus]
  map_mul' l r := by simp [modulus]

set_option maxHeartbeats 1800000 in
theorem modulus_one (l : LeviCover u) (hl : embed u l = 1) :
    coverModulus u l = 1 := by
  let p := u.frame.native
  let t := includeBlock u l.2
  have a := p.splitCoordinates
  have hη : Continuous p.W.small.subtype := continuous_subtypeVal
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set U.G))
  let dp : Measure p.large := Measure.haar
  let ds : Measure p.W.small := Measure.haar
  have hY := a.stabilizers p.hflag
  have hor := a.isometry p.space p.form
  have hj := a.middle p.space p.form
  have hker := lift_central_kernel (Y := p.Y) p.central
  have : R.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self R.dg];infer_instance
  have : U.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self U.dg];infer_instance
  have hm := p.forms.small_modular p.space hor hj p.form p.size R.dk dp R.dg ds U.dg p.diagonal
    a.image u.C₃.cont (u.C₃.finite (F.phase k).large).isCompact continuous_subtypeVal
    (a.components p.space p.form) hY hker F.cont hη p.small_ker p.paper t
  have ht : p.W.small.subtype t = u.frame.embedding l.1⁻¹ := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_right hl
  change (Measure.modularCharacter t : ℝ) = 1
  rw [hm,p.forms.modulus_eq p.space hj p.diagonal p.paper.central]
  erw [p.diagonal.small_det t]
  have he : (Gram.restriction p.Y.l (NativeCoordinates.action u.second.e
      (p.W.small.subtype t))).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro z
    change (ContinuousLinearMap.adjoint p.Y.l.toContinuousLinearMap)
      (NativeCoordinates.action u.second.e (p.W.small.subtype t) (p.Y.l z)) = z
    rw [ht,p.Y.split _ _ (p.Y.orth z),Gram.left_inverse]
  rw [ContinuousLinearMap.det,he,LinearMap.det_id,abs_one,Real.one_rpow]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
