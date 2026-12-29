import CombUnipotent.Analytic.SpecialSplitting

/-! # The Lie projection and its scalar kernel -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem special_proj_incl {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : SpecialLie ι) :
    specialProj (specialIncl x) = x := by
  apply special_incl_injective
  change traceFree (specialIncl x) = specialIncl x
  exact trace_free_of_trace_zero (special_incl_trace x)

theorem special_incl_proj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι ℂ) :
    specialIncl (specialProj X) = traceFree X := by rfl

theorem special_proj_surjective {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]  :
    Function.Surjective (specialProj : Matrix ι ι ℂ →ₗ⁅ℂ⁆ SpecialLie ι) := by
  intro x
  refine ⟨specialIncl x, ?_⟩
  apply Subtype.ext
  exact trace_free_of_trace_zero (special_incl_trace x)

theorem special_proj_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (a : ℂ) :
    specialProj (a • (1 : Matrix ι ι ℂ)) = 0 := by
  exact Subtype.ext (trace_free_scalar a)

theorem special_proj_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι ℂ)
    :
    specialProj X = 0 ↔ ∃ z : ℂ, X = z • (1 : Matrix ι ι ℂ) := by
  constructor
  · intro h
    have h' : traceFree X = 0 := congrArg Subtype.val h
    refine ⟨scalarPart X, ?_⟩
    calc
      X = traceFree X + scalarPart X • (1 : Matrix ι ι ℂ) := (matrix_split_trace X).symm
      _ = scalarPart X • (1 : Matrix ι ι ℂ) := by rw [h', zero_add]
  · rintro ⟨z, rfl⟩
    apply Subtype.ext
    exact trace_free_scalar z

theorem special_assemble_split {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι
    ℂ) :
    specialAssemble (specialSplit X) = X := by
  exact matrix_split_trace X

theorem special_split_assemble {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (q : SpecialLie
    ι × ℂ) :
    specialSplit (specialAssemble q) = q := by
  rcases q with ⟨x, a⟩
  apply Prod.ext
  · change specialProj (specialIncl x + a • (1 : Matrix ι ι ℂ)) = x
    rw [map_add]
    have hzero : specialProj (a • (1 : Matrix ι ι ℂ)) = 0 := by
      apply Subtype.ext
      change traceFree (a • (1 : Matrix ι ι ℂ)) = 0
      exact trace_free_scalar a
    rw [hzero, add_zero]
    apply Subtype.ext
    change traceFree (specialIncl x) = specialIncl x
    exact trace_free_of_trace_zero (special_incl_trace x)
  · change scalarPart (specialIncl x + a • (1 : Matrix ι ι ℂ)) = a
    rw [map_add, scalar_part_of_scalar]
    have hzero : scalarPart (specialIncl x) = 0 :=
      (scalar_part_zero_iff _).mpr (special_incl_trace x)
    rw [hzero, zero_add]

theorem special_trace_free_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι ℂ)ˣ) (X :
    Matrix ι ι ℂ) :
    traceFree (unitAdj (Matrix ι ι ℂ) g X) = unitAdj (Matrix ι ι ℂ) g (traceFree X) := by
  have hs : scalarPart (unitAdj (Matrix ι ι ℂ) g X) = scalarPart X := by
    rw [scalar_part_apply, scalar_part_apply]
    congr 1
    change (g.val * X * (g⁻¹).val).trace = X.trace
    exact matrix_trace_conjugation g X
  have h1 : unitAdj (Matrix ι ι ℂ) g (1 : Matrix ι ι ℂ) = 1 := by
    change g.val * 1 * (g⁻¹).val = 1
    rw [mul_one, Units.mul_inv]
  rw [trace_free_apply, trace_free_apply, map_sub, map_smul, hs, h1]

theorem special_proj_commutator {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X Y : Matrix
    ι ι ℂ) :
    specialIncl ⁅specialProj X, specialProj Y⁆ = ⁅X, Y⁆ := by
  rw [special_incl_bracket]
  exact trace_free_bracket X Y

theorem special_proj_difference {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X Y : Matrix
    ι ι ℂ) :
    specialProj X = specialProj Y ↔ X - Y = (scalarPart X - scalarPart Y) • 1 := by
  rw [← special_incl_injective.eq_iff, special_incl_proj, special_incl_proj,
    ← sub_eq_zero, ← map_sub, trace_free_apply, map_sub, sub_eq_zero]

end BMSZ.Counting.Analytic
