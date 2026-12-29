import CombUnipotent.Analytic.SpecialEquivalence

/-! # Projection of Lie centralizers and commutator spaces -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem special_dimension {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]  :
    finrank ℂ (SpecialLie ι) + 1 = Fintype.card ι * Fintype.card ι := by
  simpa only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one] using!
    (specialEquiv (ι := ι)).finrank_eq.symm

theorem special_coordinate_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι
    ι ℂ) :
    (specialEquiv X).1 = 0 ↔ ∃ z : ℂ, X = z • 1 := by exact special_proj_kernel X

theorem special_commuting_proj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X Y : Matrix ι
    ι ℂ) :
    ⁅specialProj X, specialProj Y⁆ = 0 ↔ ⁅X, Y⁆ = 0 := by
  rw [← special_incl_injective.eq_iff, map_zero, special_proj_commutator]

theorem special_fix_preimage {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : SpecialLie
    ι) (X : Matrix ι ι ℂ) :
    specialProj X ∈ lieFix x ↔ X ∈ lieFix (specialIncl x) := by
  change (⁅x, specialProj X⁆ = 0) ↔ (⁅specialIncl x, X⁆ = 0)
  have h := special_proj_commutator (specialIncl x) X
  rw [special_proj_incl] at h
  constructor
  · intro hx
    rw [← h, hx, map_zero]
  · intro hx
    apply special_incl_injective
    rw [h, hx, map_zero]

theorem special_fix_image {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : SpecialLie ι) :
    Submodule.map specialProj.toLinearMap (lieFix (specialIncl x)) = lieFix x := by
  ext v
  constructor
  · rintro ⟨X, hX, rfl⟩
    change ⁅specialIncl x, X⁆ = 0 at hX
    change ⁅x, specialProj X⁆ = 0
    have hmap := congrArg (fun Z => specialProj Z) hX
    simpa only [LieHom.map_lie, special_proj_incl, map_zero] using hmap
  · intro hv
    change ⁅x, v⁆ = 0 at hv
    refine ⟨specialIncl v, ?_, ?_⟩
    · change ⁅specialIncl x, specialIncl v⁆ = 0
      rw [← special_incl_bracket, hv, map_zero]
    · exact special_proj_incl v

theorem special_fix_trace_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (x : SpecialLie ι) :
    Submodule.map specialIncl (lieFix x) = lieFix (specialIncl x) ⊓ LinearMap.ker
      (Matrix.traceLinearMap ι ℂ ℂ) := by
  rw [← special_incl_lieFix x]
  simp only [Submodule.map_comap_eq, special_incl_range, inf_comm]

theorem special_fix_split {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (x : SpecialLie ι) :
    Submodule.map specialEquiv.toLinearMap (lieFix (specialIncl x)) = (lieFix x).prod (⊤ :
      Submodule ℂ ℂ) := by
  have hf (X : Matrix ι ι ℂ) : X ∈ lieFix (specialIncl x) ↔ specialProj X ∈ lieFix x := by
    change (⁅specialIncl x, X⁆ = 0) ↔ (⁅x, specialProj X⁆ = 0)
    have hc := special_proj_commutator (specialIncl x) X
    rw [special_proj_incl] at hc
    constructor
    · intro h
      apply special_incl_injective
      rw [map_zero, hc, h]
    · intro h
      rw [← hc, h, map_zero]
  ext q
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨(hf X).mp hX, Submodule.mem_top⟩
  · intro hq
    have hq' : q.1 ∈ lieFix x ∧ q.2 ∈ (⊤ : Submodule ℂ ℂ) := hq
    refine ⟨specialAssemble q, ?_, special_split_assemble q⟩
    apply (hf (specialAssemble q)).mpr
    have hfirst : specialProj (specialAssemble q) = q.1 :=
      congrArg Prod.fst (special_split_assemble q)
    rw [hfirst]
    exact hq'.1

theorem special_assemble_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : SpecialLie ι) (a b
    : ℂ) :
    ⁅specialAssemble (x, a), specialAssemble (y, b)⁆ = specialIncl ⁅x, y⁆ := by
  rw [special_incl_bracket]
  change ⁅specialIncl x + a • (1 : Matrix ι ι ℂ), specialIncl y + b • (1 : Matrix ι ι ℂ)⁆ =
    ⁅specialIncl x, specialIncl y⁆
  have h₁ (X : Matrix ι ι ℂ) : ⁅X, (1 : Matrix ι ι ℂ)⁆ = 0 := by
    change X * 1 - 1 * X = 0
    simp
  have h₂ (X : Matrix ι ι ℂ) : ⁅(1 : Matrix ι ι ℂ), X⁆ = 0 := by
    change 1 * X - X * 1 = 0
    simp
  simp only [add_lie, lie_add, smul_lie, lie_smul, h₁, h₂, smul_zero, zero_add, add_zero]

theorem special_equiv_lie {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X Y : Matrix ι ι ℂ)
    :
    specialEquiv ⁅X, Y⁆ = (⁅specialProj X, specialProj Y⁆, 0) := by
  apply Prod.ext
  · change specialProj ⁅X, Y⁆ = ⁅specialProj X, specialProj Y⁆
    exact LieHom.map_lie specialProj X Y
  · change scalarPart ⁅X, Y⁆ = 0
    rw [scalar_part_apply, LieAlgebra.matrix_trace_commutator_zero, mul_zero]

theorem special_fix_scalar_line {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (a : ℂ)
    :
    a • (1 : Matrix ι ι ℂ) ∈ lieFix X := by
  change X * (a • (1 : Matrix ι ι ℂ)) - (a • (1 : Matrix ι ι ℂ)) * X = 0
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]

end BMSZ.Counting.Analytic
