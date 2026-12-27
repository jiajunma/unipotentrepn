import CombUnipotent.Fock.CovariantLow
import CombUnipotent.Fock.CovariantBoost
import CombUnipotent.Fock.Scope

/-! # The common real curves supply all three derived operators -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open BMSZ.Theory

variable {G H K : Type} [Group G] [Group H] [Group K]

/-- External oscillator inputs for two restrictions to the same
determinant cover. Both actions use the ordinary tensor convention.
The differential is specified by the Jacobi relations on polynomial
vectors and compatibility with real curves through the identity. -/
structure Realization (X : Action (G × H)) (Y : Action (H × K)) where
  coordinates : H ≃* cover
  η : Outer →ₗ[ℂ] X.V
  ζ : Inner →ₗ[ℂ] Y.V
  outer_dense : DenseRange η
  inner_dense : DenseRange ζ
  outer : Differential (Fin 2) Unit
  inner : Differential Unit Empty
  outer_tangent : ∀ {γ A}, Curve γ A → ∀ x,
    Tangent (fun t ↦ X.act (1,coordinates.symm (γ t)) (η x))
      (η x) (η (outer.ρ (lift A) x))
  inner_tangent : ∀ {γ A}, Curve γ A → ∀ y,
    Tangent (fun t ↦ Y.act (coordinates.symm (γ t),1) (ζ y))
      (ζ y) (ζ (inner.ρ (lift A) y))

namespace Realization

variable {X : Action (G × H)} {Y : Action (H × K)} (R : Realization X Y)

/-- Matrices whose pair of infinitesimal actions belong to the span
of derivatives along common real curves. -/
def directions : Submodule ℂ Mat :=
  (derived X Y R.η R.ζ).comap ((R.outer.ρ.comp lift).prod (R.inner.ρ.comp lift))

theorem curve_mem {γ A} (h : Curve γ A) : A ∈ R.directions :=
  Submodule.subset_span ⟨fun t ↦ R.coordinates.symm (γ t),R.outer_tangent h,R.inner_tangent h⟩

theorem diagonal_mem (e : Bool) : diagonal e ∈ R.directions := by
  have h := R.directions.smul_mem Complex.I⁻¹ (R.curve_mem (circle_curve e))
  simpa [smul_smul,Complex.I_ne_zero] using h

theorem low_mem : low ∈ R.directions := by
  rw [low_span]
  apply R.directions.smul_mem
  apply R.directions.add_mem
  · exact R.curve_mem (boost_curve 1 (by simp))
  · exact R.directions.smul_mem _ (R.curve_mem (boost_curve Complex.I (by simp)))

theorem torus_mem (e : Bool) :
    (torus (pick e),torus (pick e)) ∈ derived X Y R.η R.ζ := by
  rw [← R.outer.torus_direction,← R.inner.torus_direction]
  exact R.diagonal_mem e

theorem root_mem : (root (-1) 1,root (-1) 1) ∈ derived X Y R.η R.ζ := by
  rw [← R.outer.root_direction,← R.inner.root_direction]
  exact R.low_mem

def model : Model X Y where
  η := R.η
  ζ := R.ζ
  outer_dense := R.outer_dense
  inner_dense := R.inner_dense
  a := -1
  b := 1
  creation := one_ne_zero
  first := R.torus_mem false
  second := R.torus_mem true
  lowering := R.root_mem

end Realization

/-- A replacement for the direct oscillator formulas in the
three-box test. No hypothesis of vanishing or nonvanishing occurs. -/
def JacobiModel (M : System) : Prop := Nonempty (Realization (M.ω upper middle) (M.ω middle circle))

namespace JacobiModel
variable {M : System} (h : JacobiModel M)
include h

theorem standard : M.StandardFock := ⟨h.some.model⟩

theorem printed_fails (hp : M.Printed) :
    ¬ (M.rep painting.group (M.run false painting)).Simple :=
  M.printed_fails hp h.standard

theorem test_both (hp : M.Completions) (hd : M.Separates) (hs : M.StandardSum) :
    Subsingleton (M.rep painting.group (M.run false painting)).V ∧
    Nontrivial (M.rep painting.group (M.run true painting)).V ∧
    M.run true painting ≠ M.run false painting :=
  System.test_both hp hd h.standard hs

end JacobiModel

end BMSZ.UnitaryFock.Covariant
