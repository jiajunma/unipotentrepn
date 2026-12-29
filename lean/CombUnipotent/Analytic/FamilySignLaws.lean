import CombUnipotent.Analytic.FamilyStandard
import CombUnipotent.Analytic.FamilyCoordinates
import CombUnipotent.Analytic.StandardDiagonalPeriods

/-! # Independent and simultaneous scalar signs -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_signs_add {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (k l : ι → ℕ) :
    familySigns n (k + l) = familySigns n k * familySigns n l := by
  have hsign : ∀ (m : ι → ℕ) (i : ι),
      familyUnitAt n i (familySigns n m) =
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ (m i) := by
    intro m i
    apply Units.ext
    rfl
  apply (family_unit_coordinates (n := n)).injective
  funext i
  change familyUnitAt n i (familySigns n (k + l)) =
    familyUnitAt n i (familySigns n k * familySigns n l)
  simp only [map_mul, hsign, Pi.add_apply, pow_add]

theorem family_signs_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (k : ι → ℕ) :
    (familySigns n k)⁻¹ = familySigns n k := by
  have hcoord (j : ι) (m : ι → ℕ) :
      familyUnitAt n j (familySigns n m) =
        (-1 : (Matrix (Fin (n j)) (Fin (n j)) ℂ)ˣ) ^ m j := by
    apply Units.ext
    rfl
  apply (family_unit_coordinates (n := n)).injective
  funext i
  change familyUnitAt n i ((familySigns n k)⁻¹) =
    familyUnitAt n i (familySigns n k)
  simp only [map_inv, hcoord]
  rcases neg_one_pow_eq_or
    ((Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) (k i) with h | h <;> simp [h]

theorem family_signs_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (k l : ι → ℕ) :
    familySigns n k * (familySigns n l)⁻¹ = familySigns n (k + l) := by
  have hval : ∀ (m : ι → ℕ) (i : ι),
      familyUnitAt n i (familySigns n m) =
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ m i := by
    intro m i
    apply Units.ext
    rfl
  apply (family_unit_coordinates (n := n)).injective
  funext i
  change familyUnitAt n i (familySigns n k * (familySigns n l)⁻¹) =
    familyUnitAt n i (familySigns n (k + l))
  simp only [map_mul, map_inv, hval, Pi.add_apply]
  have hinv :
      ((-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ l i)⁻¹ =
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ l i := by
    rcases neg_one_pow_eq_or
        (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ (l i) with h | h <;>
      rw [h] <;> simp
  rw [hinv, ← pow_add]

theorem family_signs_central {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (k : ι → ℕ) :
    familySigns n k ∈ Subgroup.center (FamilyAlgebra n)ˣ := by
  have hval : ∀ (e : ι → ℕ) (i : ι),
      familyUnitAt n i (familySigns n e) =
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ e i := by
    intro e i
    apply Units.ext
    rfl
  apply Subgroup.mem_center_iff.mpr
  intro w
  apply (family_unit_coordinates (n := n)).injective
  funext i
  have hc := Subgroup.mem_center_iff.mp
    ((Subgroup.center _).pow_mem matrix_central_negative (k i))
    (familyUnitAt n i w)
  simpa only [map_mul, hval] using hc

theorem family_signs_reduce {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (k : ι → ℕ) :
    familySigns n (fun i => k i % 2) = familySigns n k := by
  apply (family_unit_coordinates (n := n)).injective
  funext i
  have hcoord (e : ι → ℕ) :
      familyUnitAt n i (familySigns n e) =
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ e i := by
    apply Units.ext
    rfl
  have hpow (a : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ)
      (ha : a ^ 2 = 1) (r : ℕ) : a ^ (r % 2) = a ^ r := by
    calc
      a ^ (r % 2) = a ^ (r % 2) * 1 := (mul_one _).symm
      _ = a ^ (r % 2) * (a ^ 2) ^ (r / 2) := by
        have h1 : (1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) =
            (a ^ 2) ^ (r / 2) := by
          simp [ha]
        exact congrArg (fun z => a ^ (r % 2) * z) h1
      _ = a ^ (r % 2 + 2 * (r / 2)) := by
        rw [← pow_mul, ← pow_add]
      _ = a ^ r := by
        rw [Nat.mod_add_div]
  calc
    familyUnitAt n i (familySigns n (fun i => k i % 2)) =
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ (k i % 2) := hcoord _
    _ = (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ k i :=
      hpow _ (by simp [pow_two]) _
    _ = familyUnitAt n i (familySigns n k) := (hcoord k).symm

theorem family_signs_lift {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u : (FamilyAlgebra
    n)ˣ) :
    (∃ k : ι → ℕ, familySigns n k = u) ↔ ∀ i, familyUnitAt n i u = 1 ∨ familyUnitAt n i u = -1
      := by
  classical
  have hcoord (k : ι → ℕ) (i : ι) :
      familyUnitAt n i (familySigns n k) =
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ (k i) := by
    apply Units.ext
    rfl
  constructor
  · rintro ⟨k, rfl⟩ i
    rw [hcoord k i]
    exact neg_one_pow_eq_or (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ (k i)
  · intro h
    have hex : ∀ i : ι, ∃ e : ℕ,
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ e =
          familyUnitAt n i u := by
      intro i
      rcases h i with hi | hi
      · refine ⟨0, ?_⟩
        simp [hi]
      · refine ⟨1, ?_⟩
        simp [hi]
    choose k hk using hex
    refine ⟨k, ?_⟩
    apply (family_unit_coordinates (n := n)).injective
    funext i
    change familyUnitAt n i (familySigns n k) = familyUnitAt n i u
    exact (hcoord k i).trans (hk i)

theorem family_signs_finite {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    (Set.range (familySigns n)).Finite := by
  classical
  have hcoord : ∀ (k : ι → ℕ) (i : ι),
      familyUnitAt n i (familySigns n k) =
        (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ k i := by
    intro k i
    apply Units.ext
    rfl
  refine (Set.finite_range (fun r : ι → Fin 2 =>
    familySigns n (fun i => (r i).val))).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨fun i => ⟨k i % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  apply (family_unit_coordinates (n := n)).injective
  funext i
  simp only [hcoord]
  conv_rhs => rw [← Nat.mod_add_div (k i) 2]
  rw [pow_add, pow_mul]
  have hsq : (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ) ^ 2 = 1 := by
    apply Units.ext
    simp [pow_two]
  rw [hsq, one_pow, mul_one]

end BMSZ.Counting.Analytic
