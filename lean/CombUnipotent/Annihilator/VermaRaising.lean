import CombUnipotent.Annihilator.VermaWeightBasis
import CombUnipotent.Annihilator.VermaPolynomial
import CombUnipotent.Annihilator.SimpleDifference
import CombUnipotent.Annihilator.CorootUnique
import CombUnipotent.Annihilator.SingularRelations
import CombUnipotent.Annihilator.SimpleLowering

/-! # The simultaneous raising map in fixed PBW coordinates
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open Polynomial

/-- Apply one nonzero positive root operator for every positive root,
expressing all images in the negative PBW basis. -/
def raising (ν : B.Weight) :
    (R.presented ν).V →ₗ[ℂ] (R.positive → Multiset R.positive →₀ ℂ) :=
  LinearMap.pi fun a ↦ (R.presentedBasis ν).repr.toLinearMap.comp
    ((R.presented ν).d (D.gen (R.fixed_triple a).choose))

theorem raising_column (ν δ : B.Weight) (i : R.weightIndex δ) (a : R.positive) :
    R.raising ν (R.weightColumns ν δ i) a = R.coefficients ν
      (D.gen (R.fixed_triple a).choose * word R.lower (R.multiplicities.symm i.val).toList) := by
  rw [weightColumns,R.exponent_apply]
  unfold coefficients
  simp only [LinearMap.comp_apply]
  change _ = (R.presentedBasis ν).repr ((R.presented ν).d (_ * _) (R.vector ν))
  rw [map_mul]
  rfl

theorem raising_iff (ν : B.Weight) (v : (R.presented ν).V) :
    R.raising ν v = 0 ↔ ∀ (a : R.positive) (x : D.L), B.HasRoot a.val x →
      (R.presented ν).d (D.gen x) v = 0 := by
  constructor
  · intro h a x hx
    obtain ⟨c,rfl⟩ := R.root_line a (R.fixed_triple a).choose_spec.1 hx
    have he : (R.presented ν).d (D.gen (R.fixed_triple a).choose) v = 0 :=
      (R.presentedBasis ν).repr.map_eq_zero_iff.mp (congrFun h a)
    rw [map_smul,map_smul,LinearMap.smul_apply,he,smul_zero]
  · intro h
    funext a
    exact (R.presentedBasis ν).repr.map_eq_zero_iff.mpr
      (h a _ (R.fixed_triple a).choose_spec.1)

end BMSZ.Counting.Continuation.AV.Flag.Roots
