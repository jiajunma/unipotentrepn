import CombUnipotent.Analytic.FamilyPrincipal
import CombUnipotent.Analytic.FamilyUniformity
import CombUnipotent.Analytic.FamilyCenter
import CombUnipotent.Analytic.FamilyDiscreteSigns
import CombUnipotent.Analytic.MatrixOrbitRows
import CombUnipotent.Analytic.MatrixEvenSigns

/-! # Ordinary row parity and the kernel condition on relative signs -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_orbit_even_components {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    EvenOrbit (unitData (FamilyAlgebra n)) (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ ∀ i,
      EvenOrbit (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (adjointOrbit (unitData (Matrix
      (Fin (n i)) (Fin (n i)) ℂ)) (x i)) := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  rw [unit_orbit_even_spec r, family_even_iff]
  apply forall_congr'
  intro i
  have ri : Represents (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ))
      (adjointOrbit (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (x i))
      (h i) (x i) (f i) := ⟨family_triple_at r.1 i, rfl⟩
  exact (unit_orbit_even_spec ri).symm

theorem family_orbit_even_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    EvenOrbit (unitData (FamilyAlgebra n)) (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ ∀ i
      j, 0 < chainCount (Matrix.toLin' (x i)) j → ∀ k, 0 < chainCount (Matrix.toLin' (x i)) k →
      (j+1) % 2 = (k+1) % 2 := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  rw [unit_orbit_even_spec r, family_even_iff]
  apply forall_congr'
  intro i
  have ri : Represents (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ))
      (adjointOrbit (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (x i))
      (h i) (x i) (f i) := ⟨family_triple_at r.1 i, rfl⟩
  exact (unit_orbit_even_spec ri).symm.trans (matrix_orbit_even_rows (hx i))

theorem family_even_neutral_signs {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) :
    EvenWeights h ↔ ∃ k : ι → ℕ, familySigns n k = neutralExp (unitData (FamilyAlgebra n)) h := by
  have hs : EvenWeights h ↔ ∃ k : ι → ℕ, familySigns n k = neutralExp (unitData (FamilyAlgebra n)) h := by
    rw [family_even_iff, family_signs_lift]
    apply forall_congr'
    intro i
    rw [family_neutral_at]
    exact matrix_even_sign (family_triple_at t i)
  exact hs

theorem family_orbit_even_signs {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    EvenOrbit (unitData (FamilyAlgebra n)) (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ ∃ k :
      ι → ℕ, ∀ i, chainUniform (Matrix.toLin' (x i)) ((-1 : ℂ)^(k i)) := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  have hs : EvenWeights h ↔ ∃ k : ι → ℕ, familySigns n k = neutralExp (unitData (FamilyAlgebra n)) h := by
    rw [family_even_iff, family_signs_lift]
    apply forall_congr'
    intro i
    rw [family_neutral_at]
    exact matrix_even_sign (family_triple_at r.1 i)
  rw [unit_orbit_even_spec r, hs]
  apply exists_congr
  intro k
  exact eq_comm.trans (family_sign_test r.1 k)

theorem family_quotient_fixed_sign {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) (N : Subgroup (FamilyAlgebra n)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd : IsDiscrete (N : Set (FamilyAlgebra n)ˣ))
    (k : ι → ℕ) (hs : ∀ i, chainUniform (Matrix.toLin' (x i)) ((-1 : ℂ)^(k i))) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n)
      (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ familySigns n k * (familySigns n (fun i =>
      n i + 1))⁻¹ ∈ N := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  rw [unit_quotient_neutral N hN hd (family_principal_generators n) r,
    family_relative_sign r.1 hs]

theorem family_quotient_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) (N : Subgroup (FamilyAlgebra n)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd : IsDiscrete (N : Set (FamilyAlgebra n)ˣ)) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n)
      (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ ∃ k : ι → ℕ, (∀ i, chainUniform
      (Matrix.toLin' (x i)) ((-1 : ℂ)^(k i))) ∧ familySigns n k * (familySigns n (fun i => n i +
      1))⁻¹ ∈ N := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  have hw := unit_quotient_neutral N hN hd (family_principal_generators n) r
  constructor
  · intro ha
    have he := (unit_orbit_even_spec r).mp
      (quotient_orbit_even_source (unitData (FamilyAlgebra n)) N hN hd
        (family_principal_generators n) ha)
    have hs : EvenWeights h ↔
        ∃ k : ι → ℕ, familySigns n k = neutralExp (unitData (FamilyAlgebra n)) h := by
      rw [family_even_iff, family_signs_lift]
      constructor
      · intro hEven i
        rw [family_neutral_at]
        exact (matrix_even_sign (family_triple_at r.1 i)).mp (hEven i)
      · intro hSigns i
        apply (matrix_even_sign (family_triple_at r.1 i)).mpr
        rw [← family_neutral_at i h]
        exact hSigns i
    obtain ⟨k, hk⟩ := hs.mp he
    have hu := (family_sign_test r.1 k).mp hk.symm
    refine ⟨k, hu, ?_⟩
    rw [← family_relative_sign r.1 hu]
    exact hw.mp ha
  · rintro ⟨k, hu, hk⟩
    apply hw.mpr
    rw [family_relative_sign r.1 hu]
    exact hk

theorem family_sign_kernel_involutions {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u :
    (FamilyAlgebra n)ˣ) :
    u ∈ (familySignKernel n) ↔ u ∈ Subgroup.center (FamilyAlgebra n)ˣ ∧ u ^ 2 = 1 := by
  constructor
  · intro hu
    exact ⟨family_sign_kernel_central n hu, family_sign_order_bound u hu⟩
  · rintro ⟨hc, hu⟩
    exact family_sign_of_involutions u ((family_unit_center u).mp hc) hu

theorem family_defect_even {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) :
    neutralDefect (unitData (FamilyAlgebra n)) (familyPrincipal n) h ∈ (familySignKernel n) ↔
      EvenWeights h := by
  have hv := family_reference_in_sign_kernel n
  constructor
  · intro hd
    apply (unit_central_neutral t).mp
    apply family_sign_kernel_central n
    simpa only [neutralDefect, mul_assoc, inv_mul_cancel, mul_one] using
      (familySignKernel n).mul_mem hd hv
  · intro he
    have hs : EvenWeights h ↔ ∃ k : ι → ℕ, familySigns n k = neutralExp (unitData (FamilyAlgebra n)) h := by
      rw [family_even_iff, family_signs_lift]
      apply forall_congr'
      intro i
      rw [family_neutral_at]
      exact matrix_even_sign (family_triple_at t i)
    have hE : neutralExp (unitData (FamilyAlgebra n)) h ∈ (familySignKernel n) :=
      (family_sign_kernel_iff _).mpr (hs.mp he)
    simpa only [neutralDefect] using
      (familySignKernel n).mul_mem hE ((familySignKernel n).inv_mem hv)

end BMSZ.Counting.Analytic
