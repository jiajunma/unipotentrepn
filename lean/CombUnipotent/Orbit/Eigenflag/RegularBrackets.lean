import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # Regularity of every bracket and of the normalized frame -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

variable [FiniteDimensional ℂ V] {p : Brackets V k}

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {F : E → Brackets V k}

/-- Evaluation at a choice of rows, linear in the alternating tensor. -/
def bracket_functional (L : Fin k → Dual ℂ V) : Dual ℂ (Brackets V k) where
  toFun p := p L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℂ V] in
theorem regular_vector.bracket (hf : regular_vector e F) (L : Fin k → Dual ℂ V) :
    regular e (fun y ↦ F y L) := hf (bracket_functional L)

theorem regular_vector.normalized (hf : regular_vector e F)
    (h₀ : F 0 L ≠ 0) (i : Fin k) :
    regular_vector e (fun y ↦ normalized_columns L (F y) i) :=
  regular_vector.scale (regular.inv (hf.bracket L) h₀) (hf.map (bracket_column L i))

omit [FiniteDimensional ℂ V] in
theorem regular_vector.frame {w : E → Fin k → V}
    (hw : ∀ j, regular_vector e (fun y ↦ w y j)) (L : Fin k → Dual ℂ V) :
    regular_vector e (fun y ↦ frame_operator L (w y)) := by
  unfold frame_operator
  exact regular_vector.sum (fun j ↦ (hw j).map (LinearMap.smulRightₗ (L j)))

omit [FiniteDimensional ℂ V] in
theorem regular_vector.plucker_det {w : E → Fin k → V}
    (hw : ∀ j, regular_vector e (fun y ↦ w y j)) (L : Fin k → Dual ℂ V) :
    regular e (fun y ↦ plucker (w y) L) := by
  simp only [BMSZ.Orbit.Eigenflag.plucker_det]
  exact regular.det (fun i j ↦ hw j (L i))

end BMSZ.Orbit.Eigenflag
