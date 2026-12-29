import CombUnipotent.Analytic.FamilyKernels

/-! # The full sign group and the common cyclic kernel -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_sign_kernel_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u :
    (FamilyAlgebra n)ˣ) :
    u ∈ (familySignKernel n) ↔ ∃ k : ι → ℕ, familySigns n k = u := by
  constructor
  · intro hu
    change u ∈ Subgroup.closure (Set.range (familySigns n)) at hu
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
        exact hx
    | one =>
        have ho : familySigns n (fun _ => 0) = 1 := by
          apply Units.ext
          funext i
          exact congrArg Units.val
            (pow_zero (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ))
        exact ⟨fun _ => 0, ho⟩
    | mul x y hx hy ihx ihy =>
        obtain ⟨k, hk⟩ := ihx
        obtain ⟨l, hl⟩ := ihy
        refine ⟨k + l, ?_⟩
        calc
          familySigns n (k + l) = familySigns n k * familySigns n l :=
            family_signs_add k l
          _ = x * y := by rw [hk, hl]
    | inv x hx ih =>
        obtain ⟨k, hk⟩ := ih
        refine ⟨k, ?_⟩
        calc
          familySigns n k = (familySigns n k)⁻¹ :=
            (family_signs_inverse k).symm
          _ = x⁻¹ := by rw [hk]
  · rintro ⟨k, rfl⟩
    change familySigns n k ∈ Subgroup.closure (Set.range (familySigns n))
    exact Subgroup.subset_closure ⟨k, rfl⟩

theorem family_sign_kernel_central {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    (familySignKernel n) ≤ Subgroup.center (FamilyAlgebra n)ˣ := by
  unfold familySignKernel
  apply (Subgroup.closure_le _).mpr
  rintro u ⟨k, hk⟩
  subst u
  exact family_signs_central k

theorem family_sign_kernel_finite {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    ((familySignKernel n) : Set (FamilyAlgebra n)ˣ).Finite := by
  apply (family_signs_finite n).subset
  intro u hu
  change u ∈ Subgroup.closure (Set.range (familySigns n)) at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one =>
      refine ⟨fun _ => 0, ?_⟩
      apply Units.ext
      funext i
      exact congrArg Units.val (pow_zero (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ))
  | mul x y hx hy ihx ihy =>
      obtain ⟨k, hk⟩ := ihx
      obtain ⟨l, hl⟩ := ihy
      refine ⟨k + l, ?_⟩
      calc
        familySigns n (k + l) = familySigns n k * familySigns n l := family_signs_add k l
        _ = x * y := by rw [hk, hl]
  | inv x hx ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k, ?_⟩
      calc
        familySigns n k = (familySigns n k)⁻¹ := (family_signs_inverse k).symm
        _ = x⁻¹ := by rw [hk]

theorem family_sign_kernel_normal {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    (familySignKernel n).Normal := by
  apply Subgroup.normal_of_le_center
  unfold familySignKernel
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨k, rfl⟩
  exact family_signs_central k

theorem family_common_le_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    (familyCommonKernel n) ≤ (familySignKernel n) := by
  apply Subgroup.zpowers_le.mpr
  have h : familySigns n (fun _ => 1) = (-1 : (FamilyAlgebra n)ˣ) := by
    apply Units.ext
    funext i
    exact congrArg Units.val (pow_one (-1 : (Matrix (Fin (n i)) (Fin (n i)) ℂ)ˣ))
  rw [← h]
  apply Subgroup.subset_closure
  exact ⟨fun _ => 1, rfl⟩

theorem family_common_minimal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (N : Subgroup
    (FamilyAlgebra n)ˣ) :
    (familyCommonKernel n) ≤ N ↔ (-1 : (FamilyAlgebra n)ˣ) ∈ N := by
  change Subgroup.zpowers (-1 : (FamilyAlgebra n)ˣ) ≤ N ↔ (-1 : (FamilyAlgebra n)ˣ) ∈ N
  exact Subgroup.zpowers_le

theorem family_common_central {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    (familyCommonKernel n) ≤ Subgroup.center (FamilyAlgebra n)ˣ := by
  change Subgroup.zpowers (-1 : (FamilyAlgebra n)ˣ) ≤ Subgroup.center (FamilyAlgebra n)ˣ
  apply Subgroup.zpowers_le.mpr
  apply Subgroup.mem_center_iff.mpr
  intro u
  apply Units.ext
  simp [mul_neg, neg_mul]

theorem family_common_normal {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    (familyCommonKernel n).Normal := by
  apply Subgroup.normal_of_le_center
  apply Subgroup.zpowers_le.mpr
  apply Subgroup.mem_center_iff.mpr
  intro u
  apply Units.ext
  simp

end BMSZ.Counting.Analytic
