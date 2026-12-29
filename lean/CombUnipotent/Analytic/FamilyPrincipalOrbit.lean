import CombUnipotent.Analytic.FamilyMinimum

/-! # Principal orbits and simultaneous conjugators in a product -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_minimal_components {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    MinimalCentralizer x ↔ ∀ i, MinimalCentralizer (x i) := by
  rw [family_minimal_dimension hx, family_fix_extremal hx]
  exact forall_congr' fun i => (matrix_minimal_dimension (hx i)).symm

theorem family_minimal_profiles {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    MinimalCentralizer x ↔ ∀ i k, matrixPowerRank (x i) k = n i - k := by
  rw [family_minimal_dimension hx, family_fix_extremal hx]
  exact forall_congr' fun i =>
    (matrix_minimal_dimension (hx i)).symm.trans (matrix_minimal_ranks (hx i))

theorem family_minimal_kernels {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    MinimalCentralizer x ↔ ∀ i, finrank ℂ (ker (Matrix.toLin' (x i))) ≤ 1 := by
  refine (family_minimal_dimension hx).trans ((family_fix_extremal hx).trans ?_)
  exact forall_congr' fun i =>
    (matrix_minimal_dimension (hx i)).symm.trans (matrix_minimal_kernel (hx i))

theorem family_minimal_orbit {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    MinimalCentralizer x ↔ x ∈ adjointOrbit (unitData (FamilyAlgebra n)) (familyRaising n) := by
  rw [family_minimal_dimension hx, family_fix_extremal hx, family_orbit_iff]
  refine forall_congr' fun i => ?_
  exact (matrix_minimal_dimension (hx i)).symm.trans (matrix_reference_orbit (hx i))

theorem family_unique_principal {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    UniquePrincipal (unitData (FamilyAlgebra n)) := by
  intro p u v q x y t s hm hn
  apply family_orbit_iff.mpr
  intro i
  have hzu := (family_triple_components t).1
  have hzx := (family_triple_components s).1
  have hmu : MinimalCentralizer (u i) :=
    (matrix_minimal_dimension (hzu i)).mpr
      ((family_fix_extremal hzu).mp ((family_minimal_dimension hzu).mp hm) i)
  have hmx : MinimalCentralizer (x i) :=
    (matrix_minimal_dimension (hzx i)).mpr
      ((family_fix_extremal hzx).mp ((family_minimal_dimension hzx).mp hn) i)
  exact (matrix_unique_principal (n i)) (p i) (u i) (v i) (q i) (x i) (y i)
    (family_triple_at t i) (family_triple_at s i) hmu hmx

theorem family_minimal_joint {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (hm : MinimalCentralizer e) :
    ∃ g : (FamilyAlgebra n)ˣ, e = unitAdj (FamilyAlgebra n) g (familyRaising n) ∧ h = unitAdj
      (FamilyAlgebra n) g (familyPrincipal n) := by
  have hz : ∀ i, IsNilpotent (e i) := (family_triple_components t).1
  have hm' : ∀ i, MinimalCentralizer (e i) := by
    intro i
    exact (matrix_minimal_dimension (hz i)).mpr
      ((family_fix_extremal hz).mp ((family_minimal_dimension hz).mp hm) i)
  choose g hg hp using fun i =>
    matrix_minimal_joint (family_triple_at t i) (hm' i)
  exact ⟨familyUnits n g, funext hg, funext hp⟩

theorem family_standard_minimal {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    MinimalCentralizer (familyRaising n) := by
  exact family_minimal_of_components (fun i => (matrix_principal_witness (n i)).2.2)

end BMSZ.Counting.Analytic
