import CombUnipotent.Orbit.Eigenflag.BracketColumn

/-! # An explicit frame on each nonzero bracket chart -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {P : Submodule ℂ V} {v : Fin k → V} {L : Fin k → Dual ℂ V}

variable [FiniteDimensional ℂ V] {p : Brackets V k}

def normalized_columns (L : Fin k → Dual ℂ V) (p : Brackets V k) : Fin k → V :=
  fun j ↦ (p L)⁻¹ • bracket_column L j p

theorem normalized_test (hp : p L ≠ 0) (i j : Fin k) :
    L i (normalized_columns L p j) = if i = j then 1 else 0 := by
  rw [normalized_columns,map_smul,bracket_column_test,smul_eq_mul,mul_ite,
    inv_mul_cancel₀ hp,mul_zero]

theorem normalized_bracket (hp : p L ≠ 0) : plucker (normalized_columns L p) L = 1 := by
  have he : (Matrix.of fun i j ↦ L i (normalized_columns L p j)) = 1 := by
    ext i j
    exact (normalized_test hp i j).trans (Matrix.one_apply.symm)
  rw [plucker_det,he,Matrix.det_one]

theorem normalized_independent (hp : p L ≠ 0) :
    LinearIndependent ℂ (normalized_columns L p) :=
  plucker_independent (by rw [normalized_bracket hp];exact one_ne_zero : plucker _ L ≠ 0)

def bracket_plane (L : Fin k → Dual ℂ V) (p : Brackets V k) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (normalized_columns L p))

theorem bracket_dimension (hp : p L ≠ 0) : finrank ℂ (bracket_plane L p) = k :=
  (finrank_span_eq_card (normalized_independent hp)).trans (Fintype.card_fin _)

end BMSZ.Orbit.Eigenflag
