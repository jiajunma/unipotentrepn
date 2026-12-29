import CombUnipotent.Analytic.MatrixGrading
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.DiscreteSubset

/-! # Finiteness and size of the scalar kernel -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix.SpecialLinearGroup

theorem special_center_card {ι : Type*} [Fintype ι] [DecidableEq ι]  :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup ι ℂ)) = max (Fintype.card ι) 1 := by
  have hk : max (Fintype.card ι) 1 ≠ 0 := by omega
  letI : NeZero (max (Fintype.card ι) 1) := ⟨hk⟩
  have e : Subgroup.center (Matrix.SpecialLinearGroup ι ℂ) ≃*
      rootsOfUnity (max (Fintype.card ι) 1) ℂ :=
    Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity
  exact (Nat.card_congr e.toEquiv).trans
    (Complex.isPrimitiveRoot_exp (max (Fintype.card ι) 1) hk).card_rootsOfUnity

theorem special_center_finite {ι : Type*} [Fintype ι] [DecidableEq ι]  :
    (Subgroup.center (Matrix.SpecialLinearGroup ι ℂ) : Set (Matrix.SpecialLinearGroup ι
      ℂ)).Finite := by
  let k := max (Fintype.card ι) 1
  letI : NeZero k := ⟨by dsimp [k]; omega⟩
  letI : Finite (rootsOfUnity k ℂ) := inferInstance
  letI : Finite (Subgroup.center (Matrix.SpecialLinearGroup ι ℂ)) :=
    Finite.of_equiv (rootsOfUnity k ℂ)
      (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := ι) (R := ℂ)).symm.toEquiv
  exact Set.toFinite _

theorem special_center_discrete {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]  :
    IsDiscrete (Subgroup.center (Matrix.SpecialLinearGroup ι ℂ) : Set (Matrix.SpecialLinearGroup
      ι ℂ)) := by
  letI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  letI : Finite (rootsOfUnity (Fintype.card ι) ℂ) := inferInstance
  haveI : Finite (Subgroup.center (Matrix.SpecialLinearGroup ι ℂ)) :=
    Finite.of_equiv (rootsOfUnity (Fintype.card ι) ℂ)
      (center_equiv_rootsOfUnity' (R := ℂ) (Classical.arbitrary ι)).symm.toEquiv
  apply Set.Finite.isDiscrete
  change Finite (Subgroup.center (Matrix.SpecialLinearGroup ι ℂ))
  infer_instance

theorem special_central_scalar_power {ι : Type*} [Fintype ι] [DecidableEq ι] {g :
    Matrix.SpecialLinearGroup ι ℂ} (hg : g ∈ Subgroup.center (Matrix.SpecialLinearGroup ι ℂ)) (i :
    ι) :
    (g i i) ^ Fintype.card ι = 1 := by
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  change (g.val i i) ^ Fintype.card ι = 1
  rw [← he, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  exact hr

theorem special_central_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {g :
    Matrix.SpecialLinearGroup ι ℂ} (hg : g ∈ Subgroup.center (Matrix.SpecialLinearGroup ι ℂ)) (i j
    k : ι) :
    g.val j k = if j = k then g.val i i else 0 := by
  have h := congrArg (fun X : Matrix ι ι ℂ => X j k) (scalar_eq_self_of_mem_center hg i).symm
  simpa [Matrix.scalar_apply, Matrix.diagonal_apply] using h

theorem special_center_entry_inj {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Function.Injective (fun z : Subgroup.center (Matrix.SpecialLinearGroup ι ℂ) ↦ z.val.val i i)
      := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  exact (Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center x.property i).symm.trans
    ((congrArg (Matrix.scalar ι) h).trans
      (Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center y.property i))

theorem special_center_exponent {ι : Type*} [Fintype ι] [DecidableEq ι] {g :
    Matrix.SpecialLinearGroup ι ℂ} (hg : g ∈ Subgroup.center (Matrix.SpecialLinearGroup ι ℂ)) :
    g ^ Fintype.card ι = 1 := by
  obtain ⟨z, hz, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  apply Subtype.ext
  change (↑(g ^ Fintype.card ι) : Matrix ι ι ℂ) = (↑(1 : Matrix.SpecialLinearGroup ι ℂ) : Matrix ι ι ℂ)
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, ← he, ← map_pow, hz, map_one]

theorem special_central_kernel_exponent {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Subgroup
    (Matrix.SpecialLinearGroup ι ℂ)} (hN : N ≤ Subgroup.center (Matrix.SpecialLinearGroup ι ℂ)) (g
    : N) :
    g ^ Fintype.card ι = 1 := by
  obtain ⟨r, hr, he⟩ :=
    Matrix.SpecialLinearGroup.mem_center_iff.mp (hN g.property)
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, ← he]
  rw [← map_pow]
  simpa [hr]

theorem special_negative_det_iff {ι : Type*} [Fintype ι] [DecidableEq ι]  :
    (-(1 : Matrix ι ι ℂ)).det = 1 ↔ Even (Fintype.card ι) := by
  rw [Matrix.det_neg, Matrix.det_one, mul_one, neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)]

end BMSZ.Counting.Analytic
