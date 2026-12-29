import CombUnipotent.Analysis.NativeRallisDilationRatio

/-! # A left inverse of the column of the two compact blocks -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

theorem column (g : R.G) (v) :
    (rep R g⁻¹).val (e v).val = axes e (top e g *ᵥ v, bottom e g *ᵥ v) := by
  change _ = axes e ((top e g).toLin' v, (bottom e g).toLin' v)
  rw [pair_apply,LinearEquiv.apply_symm_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem axes_turn (x y) : R.space.L (axes e (x,y)) = axes e (R.space.d • y,x) := by
  rw [axes_apply,map_add,R.space.L_sq,axes_apply,map_smul,Submodule.coe_smul_of_tower,add_comm]

theorem first_row (z : R.native.K) (x y) :
    ((axes e).symm ((rep R z.val⁻¹).val (axes e (x,y)))).1 =
      top e z.val *ᵥ x + R.space.d • (bottom e z.val *ᵥ y) := by
  have hl (v) : R.space.L ((rep R z.val⁻¹).val v) =
      (rep R z.val⁻¹).val (R.space.L v) := (z⁻¹).prop.2 v
  rw [axes_apply,map_add,← hl,column,column,axes_turn,map_add,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  rfl

theorem left_inverse (z : R.native.K) :
    top e z.val⁻¹ * top e z.val + R.space.d • (bottom e z.val⁻¹ * bottom e z.val) = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (_ + _ : Matrix ι ι ℂ) *ᵥ v = (1 : Matrix ι ι ℂ) *ᵥ v
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.one_mulVec]
  have h := first_row e z⁻¹ (top e z.val *ᵥ v) (bottom e z.val *ᵥ v)
  rw [Subgroup.coe_inv,inv_inv,← column] at h
  have hi : (rep R z.val).val ((rep R z.val⁻¹).val (e v).val) = (e v).val := by
    change (rep R z.val * rep R z.val⁻¹).val (e v).val = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [hi,← axes_zero,LinearEquiv.symm_apply_apply] at h
  exact h.symm

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
