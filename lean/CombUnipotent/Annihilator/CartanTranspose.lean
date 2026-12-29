import CombUnipotent.Annihilator.Coherent

/-! # The transpose action on the Cartan -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Right action on points of the Cartan by transpose. -/
def transpose (g : R.weyl) (x : B.h) : B.h :=
  (Module.evalEquiv ℂ B.h).symm (((Module.evalEquiv ℂ B.h) x).comp g.val.toLinearMap)

theorem transpose_eval (g : R.weyl) (x : B.h) (ν : B.Weight) :
    ν (R.transpose g x) = g.val ν x :=
  LinearMap.congr_fun ((Module.evalEquiv ℂ B.h).apply_symm_apply _) ν

theorem transpose_mul (g h : R.weyl) (x : B.h) :
    R.transpose (g*h) x = R.transpose h (R.transpose g x) := by
  apply (Module.evalEquiv ℂ B.h).injective
  apply LinearMap.ext
  intro ν
  change ν _ = ν _
  rw [R.transpose_eval,R.transpose_eval,R.transpose_eval]
  rfl

theorem transpose_one (x : B.h) : R.transpose 1 x = x := by
  apply (Module.evalEquiv ℂ B.h).injective
  exact LinearMap.ext fun ν ↦ R.transpose_eval 1 x ν

end BMSZ.Counting.Continuation.AV.Flag.Roots
