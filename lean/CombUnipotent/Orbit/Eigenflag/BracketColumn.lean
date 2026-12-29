import CombUnipotent.Orbit.Eigenflag.PluckerTensor

/-! # Linear recovery of the frame columns by biduality -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

variable [FiniteDimensional ℂ V] {p : Brackets V k}

/-- Vectors of the frame are recovered by changing one covector
and identifying the resulting functional on the dual by biduality. -/
def replacement (L : Fin k → Dual ℂ V) (j : Fin k) :
    Brackets V k →ₗ[ℂ] Dual ℂ (Dual ℂ V) where
  toFun p :=
    { toFun := fun b ↦ p (Function.update L j b)
      map_add' := fun b c ↦ p.map_update_add L j b c
      map_smul' := fun a b ↦ p.map_update_smul L j a b }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def bracket_column (L : Fin k → Dual ℂ V) (j : Fin k) : Brackets V k →ₗ[ℂ] V :=
  (Module.evalEquiv ℂ V).symm.toLinearMap.comp (replacement L j)

theorem bracket_column_eval (p : Brackets V k) (L : Fin k → Dual ℂ V) (j : Fin k)
    (b : Dual ℂ V) : b (bracket_column L j p) = p (Function.update L j b) :=
  DFunLike.congr_fun ((Module.evalEquiv ℂ V).apply_symm_apply (replacement L j p)) b

theorem bracket_column_test (p : Brackets V k) (L : Fin k → Dual ℂ V) (i j : Fin k) :
    L i (bracket_column L j p) = if i = j then p L else 0 := by
  rw [bracket_column_eval]
  by_cases he : i = j
  · subst i
    rw [ite_eq_left rfl,Function.update_eq_self]
  · rw [ite_eq_right he]
    exact p.map_update_self L (Ne.symm he)

end BMSZ.Orbit.Eigenflag
