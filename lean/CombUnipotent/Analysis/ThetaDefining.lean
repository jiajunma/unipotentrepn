import CombUnipotent.Analysis.ThetaCompactChart
import CombUnipotent.Analysis.ThetaTraceTensor

/-! # The defining representation on the finite cover -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Theta

open BMSZ.Analysis.SectionTen.Moment QuotientDual HarishChandra StarExact.Decay
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open BMSZ.Analysis.Polar.Lie BMSZ.Analysis.OpenCell.Compact
open scoped Classical Matrix.Norms.Operator

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)

def defining (S : ClassicalGroup) : S.G →* Module.End ℂ S.V :=
  (op S.matrix).comp S.native.cover.proj

def matrixTest (v : S.V) (L : Module.Dual ℂ S.V) : Mat S.V →ₗ[ℝ] ℂ where
  toFun m := L ((matrices S.space).symm m v)
  map_add' x y := by rw [map_add,LinearMap.add_apply,map_add]
  map_smul' t x := by rw [map_smul,LinearMap.smul_apply,LinearMap.map_smul_of_tower,RingHom.id_apply]

theorem matrix_test (v : S.V) (L : Module.Dual ℂ S.V) (Z : Module.End ℂ S.V) :
    matrixTest (S := S) v L (matrices S.space Z) = L (Z v) := by
  change L ((matrices S.space).symm (matrices S.space Z) v) = _
  rw [AlgEquiv.symm_apply_apply]

theorem defining_continuous (S : ClassicalGroup) :
    weakContinuous ((defining S).comp S.native.K.subtype) := by
  intro x L
  let B := (matrixTest (S := S) x L).toContinuousLinearMap
  have h (k : S.native.K) : L (defining S k.val x) = B (S.native.represent k.val) :=
    (matrix_test x L (defining S k.val)).symm
  exact (B.continuous.comp (compact_matrix_continuous S)).congr (fun k ↦ (h k).symm)

theorem defining_velocity (i : CompactIndex S.space) :
    HarishChandra.velocity ((defining S).comp S.native.K.subtype) (compactLine d A i)
      (A.a i).val := by
  intro x L
  let B := (matrixTest (S := S) x L).toContinuousLinearMap
  have e (t : ℝ) : B (S.native.represent (motion d (toTangent S (A.a i)) t)) =
      L (defining S (compactLine d A i t).val x) := matrix_test x L _
  have h := B.hasFDerivAt.comp_hasDerivAt (0:ℝ) (Theory.GoodOscillator.velocity d
    (toTangent S (A.a i)))
  change HasDerivAt (fun t ↦ B (S.native.represent (motion d (toTangent S (A.a i)) t)))
    (matrixTest x L (matrices S.space (A.a i).val)) 0 at h
  simp only [e,matrix_test] at h
  exact h

theorem defining_cartan (k : S.native.K) : Commute S.space.S (defining S k.val) := by
  have h : S.space.theta (defining S k.val) = defining S k.val :=
    (theta_eq _).mpr ((S.matrix.mem_compact _).mp k.prop).2
  apply LinearMap.ext
  intro v
  have e := DFunLike.congr_fun h (S.space.S v)
  rw [S.space.theta_apply,S.space.S_sq] at e
  exact e

theorem defining_laplace (k : S.native.K) :
    Commute (laplace fun i ↦ (A.a i).val) (defining S k.val) :=
  A.laplace_commutes S.matrix (real S.space).subtype ⟨S.native.cover.proj k.val,k.prop⟩ _
    fun X ↦ LinearMap.ext (adjointOp_apply S.matrix _ X)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Theta
