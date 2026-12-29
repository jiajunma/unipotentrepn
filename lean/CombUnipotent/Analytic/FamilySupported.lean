import CombUnipotent.Analytic.FamilyModel

/-! # Single-coordinate Lie subalgebras and fixed spaces -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_single_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (x :
    FamilyAlgebra n) (v : Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    ⁅x, (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v⁆ =
      (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) ⁅x i, v⁆ := by
  funext j
  change ⁅x j, ((LinearMap.single ℂ (fun k => Matrix (Fin (n k)) (Fin (n k)) ℂ) i) v) j⁆ =
    ((LinearMap.single ℂ (fun k => Matrix (Fin (n k)) (Fin (n k)) ℂ) i) (⁅x i, v⁆)) j
  by_cases hj : j = i
  · subst j
    simp [LinearMap.single_apply]
  · simp [LinearMap.single_apply, Pi.single_apply, hj, Ne.symm hj]

theorem family_distinct_lie {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (j : ι)
    (hij : i ≠ j) (v : Matrix (Fin (n i)) (Fin (n i)) ℂ) (w : Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    ⁅(LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v, (LinearMap.single ℂ
      (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) j) w⁆ = 0 := by
  funext k
  change ⁅(Pi.single i v : FamilyAlgebra n) k, (Pi.single j w : FamilyAlgebra n) k⁆ = 0
  by_cases hki : k = i
  · subst k
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij]
    exact lie_zero v
  · by_cases hkj : k = j
    · subst k
      rw [Pi.single_eq_of_ne hki, Pi.single_eq_same]
      exact zero_lie w
    · rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      exact lie_zero 0

theorem family_single_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x : FamilyAlgebra
    n) :
    ∑ i, (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) (x i) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb, Ne.symm hb]
  · intro h
    exact (h (Finset.mem_univ j)).elim

theorem family_single_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (u :
    (FamilyAlgebra n)ˣ) (v : Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    (unitData (FamilyAlgebra n)).adj u ((LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n
      i)) ℂ) i) v) = (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i)
      ((unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)).adj (familyUnitAt n i u) v) := by
  change u.val * (LinearMap.single ℂ (fun k => Matrix (Fin (n k)) (Fin (n k)) ℂ) i) v * u.inv =
    (LinearMap.single ℂ (fun k => Matrix (Fin (n k)) (Fin (n k)) ℂ) i) (u.val i * v * u.inv i)
  funext j
  by_cases hj : j = i
  · subst j
    simp [LinearMap.single_apply]
  · simp [LinearMap.single_apply, hj, Ne.symm hj]

theorem family_single_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (x :
    FamilyAlgebra n) (v : Matrix (Fin (n i)) (Fin (n i)) ℂ) (z : ℂ) :
    ⁅x, (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v⁆ = z •
      (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v ↔ ⁅x i, v⁆ = z • v := by
  let S := LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i
  have hSi : (S v) i = v := by
    simp [S, LinearMap.single_apply]
  have hSj : ∀ {j : ι}, j ≠ i → (S v) j = 0 := by
    intro j hj
    simp [S, LinearMap.single_apply, Pi.single_eq_of_ne hj]
  change ⁅x, S v⁆ = z • S v ↔ ⁅x i, v⁆ = z • v
  constructor
  · intro h
    have h' := congrFun h i
    change ⁅x i, (S v) i⁆ = z • (S v) i at h'
    simpa [hSi] using h'
  · intro h
    funext j
    change ⁅x j, (S v) j⁆ = z • (S v) j
    by_cases hj : j = i
    · subst j
      simpa [hSi] using h
    · rw [hSj hj]
      simp

theorem family_single_fix {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (x :
    FamilyAlgebra n) (v : Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    (LinearMap.single ℂ (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i) v ∈ lieFix x ↔ v ∈ lieFix
      (x i) := by
  let S := LinearMap.single ℂ (fun k => Matrix (Fin (n k)) (Fin (n k)) ℂ) i
  change ⁅x, S v⁆ = 0 ↔ ⁅x i, v⁆ = 0
  constructor
  · intro h
    have hi := congrFun h i
    change ⁅x i, (S v) i⁆ = 0 at hi
    simpa [S, LinearMap.single_apply] using hi
  · intro h
    funext j
    change ⁅x j, (S v) j⁆ = 0
    by_cases hj : j = i
    · subst j
      simpa [S, LinearMap.single_apply] using h
    · have hSv : (S v) j = 0 := by
        simp [S, LinearMap.single_apply, hj, Ne.symm hj]
      simp [hSv]

theorem family_fix_product {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x : FamilyAlgebra
    n) :
    Nonempty ((lieFix x) ≃ₗ[ℂ] (∀ i, lieFix (x i))) := by
  refine ⟨{
    toFun := fun y => fun i =>
      ⟨y.val i, congrFun (show ⁅x, y.val⁆ = 0 from y.property) i⟩
    invFun := fun v =>
      ⟨fun i => (v i).val, funext fun i => (v i).property⟩
    left_inv := fun y => Subtype.ext (funext fun i => rfl)
    right_inv := fun v => funext fun i => Subtype.ext rfl
    map_add' := fun y z => rfl
    map_smul' := fun c y => rfl
  }⟩

end BMSZ.Counting.Analytic
