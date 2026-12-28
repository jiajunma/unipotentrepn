import CombUnipotent.Theory.WavefrontVectorRows

/-! # The complex null plane of the actual doubling parabolic -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Module BMSZ.ClassicalSpace

variable (u : F.Coordinates k)

def nullMap : (A.V × u.split.flag) →ₗ[ℂ] R.V where
  toFun x := (F.d k).space.e.symm (x.1,u.split.j x.1 + x.2.val)
  map_add' := by
    intro x y
    rw [← map_add]
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,Prod.mk_add_mk]
    rw [add_add_add_comm]
  map_smul' := by
    intro a x
    rw [RingHom.id_apply]
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,map_smul]
    rw [← smul_add,← map_smul (F.d k).space.e.symm]
    rfl

theorem nullMap_apply (x : A.V × u.split.flag) :
    (F.d k).space.e (nullMap u x) = (x.1,u.split.j x.1 + x.2.val) :=
  (F.d k).space.e.apply_symm_apply _

theorem nullMap_injective : Function.Injective (nullMap u) := by
  intro x y h
  have he := congrArg (F.d k).space.e h
  rw [nullMap_apply,nullMap_apply,Prod.mk.injEq] at he
  refine Prod.ext he.1 (Subtype.ext ?_)
  exact add_left_cancel ((congrArg (· + x.2.val) (congrArg u.split.j he.1.symm)).trans he.2)

theorem nullMap_half :
    2 * finrank ℂ (LinearMap.range (nullMap u)) = finrank ℂ R.V := by
  rw [LinearMap.finrank_range_of_inj (nullMap_injective u),(F.d k).space.e.finrank_eq,
    Module.finrank_prod,Module.finrank_prod,u.split.rank,A.rank,U.rank,u.size]
  omega

theorem nullMap_isotropic : R.space.Null (LinearMap.range (nullMap u)) := by
  have hx (z : u.split.flag) (x : A.V) : U.space.B z.val (u.split.j x) = 0 :=
    lands u x _ (Submodule.mem_sup_left z.prop)
  have hy (x : A.V) (z : u.split.flag) : U.space.B (u.split.j x) z.val = 0 := by
    rw [U.space.B_swap,hx,mul_zero]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [(F.d k).space.form,nullMap_apply,nullMap_apply]
  simp only [map_add,LinearMap.add_apply,hx,hy,u.split.form,u.split.null _ x.2.prop _ y.2.prop,
    add_zero]
  exact neg_add_cancel _

end BMSZ.Theory.WavefrontRow
