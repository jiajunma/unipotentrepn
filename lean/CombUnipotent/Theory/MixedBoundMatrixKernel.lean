import CombUnipotent.Theory.MixedBoundMatrixPiece

/-! # Only scalar first-order operators have zero trace symbol -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} (v : Realization S D)
attribute [local instance 2000] LieRing.ofAssociativeRing


def linearSymbol : Coordinate (PBW v).V →ₗ[ℂ] Dual ℂ S.space.g where
  toFun a := (symbol v a).comp S.space.g.subtype
  map_add' a b := by
    ext x
    simp only [symbol,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.mulLeft_apply,
      map_add,Submodule.coe_add,add_mul]
  map_smul' c a := by
    ext x
    simp only [symbol,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.mulLeft_apply,
      map_smul,Submodule.coe_smul_of_tower,smul_mul_assoc,RingHom.id_apply]

theorem scalar_kernel (a : Coordinate (PBW v).V) (ha : a ∈ (linearSymbol v).ker) :
    ((coordinates (PBW v)).choose a).val ∈ (1 : Submodule ℂ R) := by
  let z := ((coordinates (PBW v)).choose a)
  obtain ⟨c,X,Y,h⟩ := first_piece v z.val z.prop
  have hx : X.val + Complex.I • Y.val ∈ S.space.g :=
    S.space.g.add_mem X.prop.1 (S.space.g.smul_mem _ Y.prop.1)
  have ht : (⟨_,hx⟩ : S.space.g) = 0 := by
    apply (trace_pairing S.space).1
    intro Z
    have e := DFunLike.congr_fun (LinearMap.mem_ker.mp ha) Z
    change LinearMap.trace ℂ S.V (defining v z.val * Z.val) = 0 at e
    have hZ : LinearMap.trace ℂ S.V Z.val = 0 :=
      trace_orthogonal S.space.B S.space.nondegenerate Z.prop
    rw [h,map_add,map_smul,map_one,map_add,map_smul,defining_lift,defining_lift,
      add_mul,smul_mul_assoc,one_mul,map_add,map_smul,hZ,smul_zero,zero_add] at e
    exact e
  obtain ⟨rfl,rfl⟩ := separate_real X Y (congrArg Subtype.val ht)
  change z.val ∈ (1 : Submodule ℂ R)
  rw [h,lift_zero,smul_zero,add_zero,add_zero]
  exact Submodule.smul_mem _ _ (Submodule.mem_one.mpr ⟨1,map_one _⟩)

end BMSZ.Theory.MixedBound
