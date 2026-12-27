import CombUnipotent.Theory.MixedParameterUnits

/-! # The scalar centralizer of conjugation -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Scalar

def realJ : ℂ →ₗ⋆[ℂ] ℂ where
  toFun := conj
  map_add' := map_add _
  map_smul' a b := map_mul (starRingEnd ℂ) a b

theorem real_square : JSquare false realJ := by
  intro z
  change conj (conj z) = (1 : ℂ) • z
  rw [starRingEnd_self_apply,one_smul]

def real : Scalar ℝ realJ where
  act := (algebraMap ℂ (Module.End ℂ ℂ)).comp (algebraMap ℝ ℂ)
  commutes a z := by
    change conj (a * z) = (a : ℂ) * conj z
    rw [map_mul,Complex.conj_ofReal]
  faithful := RingHom.injective _
  exhaustive f hf := by
    have e := hf 1
    change conj (f 1) = f (conj 1) at e
    rw [map_one (starRingEnd ℂ)] at e
    refine ⟨(f 1).re,?_⟩
    apply LinearMap.ext
    intro z
    change ((f 1).re : ℂ) * z = f z
    rw [Complex.conj_eq_iff_re.mp e,mul_comm]
    exact (map_smul f z 1).symm.trans (congrArg f (mul_one z))

end Scalar

end BMSZ.Theory.MixedParameter
