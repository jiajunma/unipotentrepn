import CombUnipotent.Theory.GoodParameterPolar

/-! # The negative-block determinant on a real orthogonal group -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open OrthogonalSum
open ClassicalSpace.PolarOrbit.Characters

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

theorem negative_mul (g h : C.realGroup) (hh : h.val ∈ C.compactGroup) :
    negative C (g*h) = negative C g * negative C h := by
  ext x
  have he : C.S (h.val (minus C x)) = -h.val (minus C x) := by
    rw [S_comm C h hh,S_minus,map_neg]
  rw [mul_apply_eq_comp,OrthogonalSum.neg_apply,OrthogonalSum.neg_apply,OrthogonalSum.neg_apply,
    map_add (plus C),map_add (minus C),
    plus_fixed C (S_plus _ _),plus_kills C he,minus_kills C (S_plus _ _),minus_fixed C he,
    add_zero,zero_add]
  rfl

variable (S : Stage)

def grade : S.native.K →* ℂ where
  toFun k := S.negativeDet k
  map_one' := by
    rw [Subgroup.coe_one,Stage.negativeDet,map_one]
    change LinearMap.det (negative S.space 1) = 1
    rw [show negative S.space 1 = 1 from
      LinearMap.ext (plus_add_minus _),map_one]
  map_mul' k b := by
    change LinearMap.det (negative S.space (S.matrix.rep (S.native.cover.proj (k.val*b.val)))) = _
    rw [map_mul,map_mul,negative_mul _ (S.matrix.rep (S.native.cover.proj b.val)) b.property,
      map_mul]
    rfl

theorem continuous_grade : Continuous (grade S) := by
  let L := LinearMap.toMatrix S.space.polarBasis S.space.polarBasis
  have h (g) : S.negativeDet g =
      (L (plus S.space) + S.matrix.matrix (S.native.cover.proj g) * L (minus S.space)).det := by
    unfold Stage.negativeDet negative
    rw [← LinearMap.det_toMatrix S.space.polarBasis,map_add,
      LinearMap.toMatrix_comp S.space.polarBasis S.space.polarBasis S.space.polarBasis]
    rfl
  have hm := S.native.native.continuous.comp S.native.cover.cont
  suffices Continuous S.negativeDet from this.comp continuous_subtypeVal
  rw [show S.negativeDet = _ from funext h]
  exact (continuous_const.add (hm.mul continuous_const)).matrix_det

/-- The character used after the lift is forced by the negative
compact block. Its multiplicativity on the group follows from polar
deformation. -/
theorem negative_character (d : S.toClassicalGroup.CoverData) (h : OrthogonalSign S) :
    ∃ ψ : UnitaryCharacter S.G, (∀ g, ψ.val g * ψ.val g = 1) ∧
      ∀ k : S.native.K, ψ.val k.val = S.negativeDet k := by
  refine extend d (grade S) (continuous_grade S) (fun k ↦ ?_)
  change S.negativeDet k * S.negativeDet k = 1
  rw [← native_grade]
  exact native_square S h k 0 1

end BMSZ.Theory.GoodParameter
