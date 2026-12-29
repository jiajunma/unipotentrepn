import CombUnipotent.Analytic.FamilyGeometry
import CombUnipotent.Analytic.FamilyStandard
import CombUnipotent.Analytic.MatrixPrincipalOrbit

/-! # Simultaneous completion and the least centralizer dimension -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_nilpotent_represented {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    ∃ h f : FamilyAlgebra n, Represents (unitData (FamilyAlgebra n)) (adjointOrbit (unitData
      (FamilyAlgebra n)) x) h x f := by
  choose h f ht using fun i => (matrix_nilpotent_iff_triple _).mp (hx i)
  exact ⟨h, f, family_triple_iff.mpr ht, rfl⟩

theorem family_nilpotent_iff_triple {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (x :
    FamilyAlgebra n) :
    IsNilpotent x ↔ ∃ h f : FamilyAlgebra n, Triple h x f := by
  rw [family_nilpotent_iff]
  constructor
  · intro hx
    have hex : ∀ i, ∃ h f, Triple h (x i) f :=
      fun i => (matrix_nilpotent_iff_triple (x i)).mp (hx i)
    choose h f ht using hex
    exact ⟨h, f, family_triple_iff.mpr ht⟩
  · rintro ⟨h, f, t⟩
    exact (family_triple_components t).1

theorem family_standard_triple {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    Triple (familyPrincipal n) (familyRaising n) (familyLowering n) := by
  apply family_triple_iff.mpr
  intro i
  exact matrix_string_triple (n i)

theorem family_standard_minimum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    finrank ℂ (lieFix (familyRaising n)) = (∑ i, n i) := by
  rw [family_fix_dimension]
  apply Finset.sum_congr rfl
  intro i _
  exact matrix_string_minimum (n i)

theorem family_minimal_dimension {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    MinimalCentralizer x ↔ finrank ℂ (lieFix x) = (∑ i, n i) := by
  constructor
  · intro hmin
    have htriple : Triple (familyPrincipal n) (familyRaising n) (familyLowering n) :=
      family_triple_iff.mpr (fun i => matrix_string_triple (n i))
    have hle := hmin _ _ _ htriple
    have hraising : finrank ℂ (lieFix (familyRaising n)) = ∑ i, n i := by
      rw [family_fix_dimension]
      apply Finset.sum_congr rfl
      intro i _
      exact matrix_string_minimum (n i)
    exact le_antisymm (hle.trans_eq hraising) (family_fix_minimum hx)
  · intro hdim h e f t
    rw [hdim]
    exact family_fix_minimum (family_triple_components t).1

theorem family_minimal_of_components {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hm : ∀ i, MinimalCentralizer (x i)) :
    MinimalCentralizer x := by
  intro h e f t
  rw [family_fix_dimension x, family_fix_dimension e]
  exact Finset.sum_le_sum fun i _ => hm i (h i) (e i) (f i) (family_triple_at t i)

theorem family_fix_extremal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x : FamilyAlgebra
    n} (hx : ∀ i, IsNilpotent (x i)) :
    finrank ℂ (lieFix x) = (∑ i, n i) ↔ ∀ i, finrank ℂ (lieFix (x i)) = n i := by
  rw [family_fix_dimension]
  have hlo : ∀ i, n i ≤ finrank ℂ (lieFix (x i)) := by
    intro i
    simpa only [Fintype.card_fin] using matrix_fix_minimum (hx i)
  constructor
  · intro h i
    by_contra hne
    have hlt : n i < finrank ℂ (lieFix (x i)) :=
      lt_of_le_of_ne (hlo i) (fun heq => hne heq.symm)
    have hsumlt : (∑ j, n j) < ∑ j, finrank ℂ (lieFix (x j)) :=
      Finset.sum_lt_sum (fun j _ => hlo j)
        ⟨i, Finset.mem_univ i, hlt⟩
    rw [h] at hsumlt
    exact lt_irrefl _ hsumlt
  · intro h
    exact Finset.sum_congr rfl (fun i _ => h i)

theorem family_fix_columns {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x : FamilyAlgebra
    n} (hx : ∀ i, IsNilpotent (x i)) :
    finrank ℂ (lieFix x) = ∑ i, ∑ j ∈ Finset.range (n i), BMSZ.Orbit.column (Matrix.toLin' (x
      i)) j ^ 2 := by
  rw [family_fix_dimension x]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Fintype.card_fin] using matrix_fix_columns (hx i)

end BMSZ.Counting.Analytic
