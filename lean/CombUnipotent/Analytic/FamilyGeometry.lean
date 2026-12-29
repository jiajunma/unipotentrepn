import CombUnipotent.Analytic.FamilyCoordinates
import CombUnipotent.Analytic.FamilySupported
import CombUnipotent.Analytic.MatrixFixDimension

/-! # Triples, ranks and the Lie centralizer of a product -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_triple_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} :
    Triple h e f ↔ ∀ i, Triple (h i) (e i) (f i) := by
  constructor
  · intro t i
    exact family_triple_at t i
  · intro t
    obtain ⟨hef, he, hf⟩ := family_bracket_equations t
    by_cases h0 : h = 0
    · rw [h0, zero_lie] at he hf
      have he' : (2 : ℕ) • e = 0 := he.symm
      have hf' : (2 : ℕ) • f = 0 := neg_eq_zero.mp hf.symm
      rw [← Nat.cast_smul_eq_nsmul ℂ] at he' hf'
      exact Or.inr ⟨h0,
        (smul_eq_zero.mp he').resolve_left (by norm_num),
        (smul_eq_zero.mp hf').resolve_left (by norm_num)⟩
    · exact Or.inl ⟨h0, hef, he, hf⟩

theorem family_power_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x : FamilyAlgebra
    n} (hx : ∀ i, IsNilpotent (x i)) :
    x ^ (∑ i, n i) = 0 := by
  funext i
  change (x i) ^ (∑ j, n j) = 0
  have hi : (x i) ^ n i = 0 := by
    simpa only [Fintype.card_fin] using (matrix_chain_power_bound (hx i))
  exact pow_eq_zero_of_le
    (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hi

theorem family_nilpotent_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x :
    FamilyAlgebra n) :
    IsNilpotent x ↔ ∀ i, IsNilpotent (x i) := by
  constructor
  · rintro ⟨k, hk⟩ i
    exact ⟨k, by simpa only [Pi.pow_apply, Pi.zero_apply] using congrFun hk i⟩
  · intro hx
    refine ⟨∑ i, n i, ?_⟩
    funext i
    rw [Pi.pow_apply, Pi.zero_apply]
    have hi : (x i) ^ n i = 0 := by
      simpa only [Fintype.card_fin] using matrix_chain_power_bound (hx i)
    exact pow_eq_zero_of_le
      (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hi

theorem family_orbit_ranks {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x : FamilyAlgebra
    n} (hx : ∀ i, IsNilpotent (x i)) {y : FamilyAlgebra n} :
    y ∈ adjointOrbit (unitData (FamilyAlgebra n)) x ↔ ∀ i k, matrixPowerRank (y i) k =
      matrixPowerRank (x i) k := by
  rw [family_orbit_iff]
  exact forall_congr' fun i => matrix_orbit_profile_iff (Y := y i) (hx i)

theorem family_orbit_nilpotent {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} {y : FamilyAlgebra n} (hy : y ∈ adjointOrbit (unitData (FamilyAlgebra n)) x)
    :
    (∀ i, IsNilpotent (y i)) ↔ ∀ i, IsNilpotent (x i) := by
  apply forall_congr'
  intro i
  exact matrix_orbit_nilpotent (family_orbit_iff.mp hy i)

theorem family_fix_dimension {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x :
    FamilyAlgebra n) :
    finrank ℂ (lieFix x) = ∑ i, finrank ℂ (lieFix (x i)) := by
  obtain ⟨A⟩ := family_fix_product x
  rw [A.finrank_eq, Module.finrank_pi_fintype]

theorem family_fix_minimum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x : FamilyAlgebra
    n} (hx : ∀ i, IsNilpotent (x i)) :
    (∑ i, n i) ≤ finrank ℂ (lieFix x) := by
  obtain ⟨A⟩ := family_fix_product x
  rw [A.finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Fintype.card_fin] using matrix_fix_minimum (hx i)

theorem family_triple_components {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) :
    (∀ i, IsNilpotent (e i)) ∧ ∀ i, IsNilpotent (f i) := by
  constructor
  · intro i
    exact matrix_chain_nilpotent (family_triple_at t i)
  · intro i
    exact matrix_chain_lower_nilpotent (family_triple_at t i)

end BMSZ.Counting.Analytic
