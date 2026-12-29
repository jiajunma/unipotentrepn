import CombUnipotent.Orbit.Eigenflag.ScalarMinors
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

/-! # The finite space of alternating tensors and the Plücker map -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

/-- Projective ambient space in the covector description. -/
abbrev Brackets (V : Type*) [AddCommGroup V] [Module ℂ V] (k : ℕ) :=
  (Dual ℂ V) [⋀^Fin k]→ₗ[ℂ] ℂ

theorem brackets_finite [FiniteDimensional ℂ V] (k : ℕ) :
    FiniteDimensional ℂ (Brackets V k) := by
  apply Module.Finite.of_injective (AlternatingMap.toMultilinearMapLM (S := ℂ))
  intro a b he
  exact AlternatingMap.ext fun q ↦ DFunLike.congr_fun he q

/-- The Plücker tensor evaluated on arbitrary covectors. -/
def plucker (v : Fin k → V) : Brackets V k :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun j ↦ Dual.eval ℂ V (v j))

theorem plucker_det (v : Fin k → V) (L : Fin k → Dual ℂ V) :
    plucker v L = (Matrix.of fun i j ↦ L i (v j)).det := rfl

theorem plucker_independent (h : plucker v L ≠ 0) : LinearIndependent ℂ v := by
  rw [plucker_det] at h
  exact LinearIndependent.of_comp (LinearMap.pi L) (Matrix.linearIndependent_cols_of_det_ne_zero h)

theorem plucker_unit (h : LinearIndependent ℂ v) :
    ∃ L : Fin k → Dual ℂ V, plucker v L = 1 := by
  obtain ⟨p,hp⟩ := minor_coordinates h
  refine ⟨fun i ↦ (LinearMap.proj i).comp p,?_⟩
  change (Matrix.of fun i j ↦ p (v j) i).det = 1
  rw [hp,Matrix.det_one]

theorem bracket_nonzero {p : Brackets V k} (hp : p ≠ 0) :
    ∃ L : Fin k → Dual ℂ V, p L ≠ 0 := by
  by_contra! h
  exact hp (AlternatingMap.ext h)

end BMSZ.Orbit.Eigenflag
