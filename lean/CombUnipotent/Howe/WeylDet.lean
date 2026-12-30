import CombUnipotent.Howe.WeylSupport
import CombUnipotent.Annihilator.SimpleSupport

/-! # The sign on the actual weight space -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots

theorem reflection_determinant {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (x : V) (f : Dual ℂ V) (h : f x = 2) :
    LinearMap.det (Module.reflection h).toLinearMap = -1 := by
  let b := Module.finBasis ℂ V
  let A : Matrix (Fin (finrank ℂ V)) Unit ℂ := Matrix.of fun i _ ↦ -b.repr x i
  let C : Matrix Unit (Fin (finrank ℂ V)) ℂ := Matrix.of fun _ j ↦ f (b j)
  have he : LinearMap.toMatrix b b (Module.reflection h).toLinearMap = 1 + A*C := by
    ext i j
    simp [LinearMap.toMatrix_apply,Module.reflection_apply,A,C,Matrix.mul_apply,
      Matrix.one_apply,Finsupp.single_apply,sub_eq_add_neg,mul_comm]
  have hs : C * A = Matrix.of (fun (_ _ : Unit) ↦ (-2 : ℂ)) := by
    ext i j
    have hf := congrArg f (b.sum_repr x)
    rw [map_sum,h] at hf
    simp only [map_smul,smul_eq_mul] at hf
    simp only [C,A,Matrix.mul_apply,Matrix.of_apply,mul_neg,Finset.sum_neg_distrib]
    rw [← hf]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  rw [← LinearMap.det_toMatrix b,he,Matrix.det_one_add_mul_comm,hs,Matrix.det_unique]
  norm_num

variable (R : B.Roots)

def wsign : R.weyl →* ℂ :=
  (Units.coeHom ℂ).comp (LinearEquiv.det.comp R.weyl.subtype)

theorem wsign_apply (w : R.weyl) :
    R.wsign w = LinearMap.det w.val.toLinearMap := LinearEquiv.coe_det w.val

theorem wsign_reflection (a : R.positive) : R.wsign (R.reflection a) = -1 := by
  rw [wsign_apply]
  exact reflection_determinant a.val (Dual.eval ℂ B.h (R.coroot a.val)) (R.pair _ a.prop)

end Flag.Roots

end BMSZ.Counting.Continuation.AV
