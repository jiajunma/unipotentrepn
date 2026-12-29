import CombUnipotent.Analytic.FamilyStandard
import CombUnipotent.Analytic.UnitGeneration
import CombUnipotent.Analytic.MatrixDiagonalCriterion

/-! # Coordinate maps for exponentials and the two defects -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_exp_compatible {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) :
    ExpCompatible (unitData (FamilyAlgebra n)) (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ))
      (familyUnitAt n i) (familyLieAt n i).toLinearMap := by
  intro x
  have hu : familyUnitAt n i ((unitData (FamilyAlgebra n)).exp x) =
      Units.map (familyAlgAt n i).toMonoidHom ((unitData (FamilyAlgebra n)).exp x) := by
    apply Units.ext
    rfl
  rw [hu]
  exact unit_algebra_compatible (familyAlgAt n i) x

theorem family_neutral_at {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (x :
    FamilyAlgebra n) :
    familyUnitAt n i (neutralExp (unitData (FamilyAlgebra n)) x) = neutralExp (unitData (Matrix
      (Fin (n i)) (Fin (n i)) ℂ)) (x i) := by
  have h := (unit_algebra_compatible (familyAlgAt n i)) ((π * Complex.I : ℂ) • x)
  change familyUnitAt n i ((unitData (FamilyAlgebra n)).exp ((π * Complex.I : ℂ) • x)) =
    (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).exp ((π * Complex.I : ℂ) • x i)
  calc
    _ = Units.map (familyAlgAt n i).toMonoidHom
          ((unitData (FamilyAlgebra n)).exp ((π * Complex.I : ℂ) • x)) := Units.ext rfl
    _ = _ := h

theorem family_neutral_defect_at {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (p x
    : FamilyAlgebra n) :
    familyUnitAt n i (neutralDefect (unitData (FamilyAlgebra n)) p x) = neutralDefect (unitData
      (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (p i) (x i) := by
  have hu (u : (FamilyAlgebra n)ˣ) :
      familyUnitAt n i u = Units.map (familyAlgAt n i).toMonoidHom u := by
    apply Units.ext
    rfl
  have hnat (z : FamilyAlgebra n) :
      familyUnitAt n i ((unitData (FamilyAlgebra n)).exp z) =
        (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).exp (z i) := by
    rw [hu]
    exact (unit_algebra_compatible (familyAlgAt n i)) z
  unfold neutralDefect neutralExp
  rw [map_mul, map_inv]
  exact congrArg₂ (· * ·)
    (by simpa using hnat ((π * Complex.I : ℂ) • x))
    (congrArg Inv.inv (by simpa using hnat ((π * Complex.I : ℂ) • p)))

theorem family_period_at {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (p x :
    FamilyAlgebra n) :
    familyUnitAt n i (periodDefect (unitData (FamilyAlgebra n)) p x) = periodDefect (unitData
      (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (p i) (x i) := by
  have hcompat := unit_algebra_compatible (familyAlgAt n i)
  calc
    familyUnitAt n i (periodDefect (unitData (FamilyAlgebra n)) p x)
        = Units.map (familyAlgAt n i).toMonoidHom
            (periodDefect (unitData (FamilyAlgebra n)) p x) := by
          apply Units.ext
          rfl
    _ = Units.map (familyAlgAt n i).toMonoidHom
            ((unitData (FamilyAlgebra n)).exp
              ((2 * π * Complex.I : ℂ) • x)) *
          (Units.map (familyAlgAt n i).toMonoidHom
            ((unitData (FamilyAlgebra n)).exp
              ((π * Complex.I : ℂ) • p)))⁻¹ := by
          simp only [periodDefect, neutralExp, map_mul, map_inv]
    _ = (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).exp
            ((familyAlgAt n i).toLinearMap
              ((2 * π * Complex.I : ℂ) • x)) *
          ((unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).exp
            ((familyAlgAt n i).toLinearMap
              ((π * Complex.I : ℂ) • p)))⁻¹ := by
          rw [hcompat ((2 * π * Complex.I : ℂ) • x),
            hcompat ((π * Complex.I : ℂ) • p)]
    _ = periodDefect
          (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (p i) (x i) := by
          rfl

theorem family_exp_equal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x y : FamilyAlgebra
    n) :
    unitExp x = unitExp y ↔ ∀ i, unitExp (x i) = unitExp (y i) := by
  have aux : ∀ (i : ι) (z : FamilyAlgebra n),
      familyUnitAt n i (unitExp z) = unitExp (z i) := by
    intro i z
    have h := unit_algebra_compatible (familyAlgAt n i) z
    change Units.map (familyAlgAt n i).toMonoidHom (unitExp z) =
      unitExp (z i) at h
    calc
      familyUnitAt n i (unitExp z) =
          Units.map (familyAlgAt n i).toMonoidHom (unitExp z) := by
            apply Units.ext
            rfl
      _ = unitExp (z i) := h
  constructor
  · intro hxy i
    rw [← aux i x, ← aux i y, hxy]
  · intro h
    apply Units.ext
    funext i
    have hi := h i
    rw [← aux i x, ← aux i y] at hi
    exact congrArg Units.val hi

theorem family_exp_assembly {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x : FamilyAlgebra
    n) :
    unitExp x = familyUnits n (fun i => unitExp (x i)) := by
  apply Units.ext
  funext i
  exact congrArg Units.val (unit_algebra_compatible (familyAlgAt n i) x)

theorem family_standard_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    neutralExp (unitData (FamilyAlgebra n)) (familyPrincipal n) = familySigns n (fun i => n i +
      1) := by
  apply Units.ext
  funext i
  have h := congrArg Units.val
    (unit_algebra_compatible (familyAlgAt n i)
      ((π * Complex.I : ℂ) • familyPrincipal n))
  exact h.trans (congrArg Units.val (matrix_principal_unit (n := n i)))

theorem family_period_split {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x : FamilyAlgebra
    n) :
    (unitData (FamilyAlgebra n)).exp ((2 * π * Complex.I : ℂ) • x) = 1 ↔ ∀ i, (unitData (Matrix
      (Fin (n i)) (Fin (n i)) ℂ)).exp ((2 * π * Complex.I : ℂ) • x i) = 1 := by
  have aux : ∀ i, familyUnitAt n i
      ((unitData (FamilyAlgebra n)).exp ((2 * π * Complex.I : ℂ) • x)) =
      (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).exp
        ((2 * π * Complex.I : ℂ) • x i) := by
    intro i
    calc
      familyUnitAt n i
          ((unitData (FamilyAlgebra n)).exp ((2 * π * Complex.I : ℂ) • x)) =
          Units.map (familyAlgAt n i).toMonoidHom
            ((unitData (FamilyAlgebra n)).exp ((2 * π * Complex.I : ℂ) • x)) := by
        apply Units.ext
        rfl
      _ = (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).exp
          ((2 * π * Complex.I : ℂ) • x i) :=
        unit_algebra_compatible (familyAlgAt n i)
          ((2 * π * Complex.I : ℂ) • x)
  constructor
  · intro h i
    rw [← aux i, h, map_one]
  · intro h
    apply Units.ext
    funext i
    exact congrArg Units.val ((aux i).trans (h i))

end BMSZ.Counting.Analytic
