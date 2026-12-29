import CombUnipotent.Analytic.FamilyPrincipal
import CombUnipotent.Analytic.FamilySpectrum
import CombUnipotent.Analytic.FamilySignLaws
import CombUnipotent.Analytic.MatrixOrbitEquations

/-! # Principal exponentials and equality of analytic periods in products -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_principal_exponential {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (hm : MinimalCentralizer e) :
    neutralExp (unitData (FamilyAlgebra n)) h = familySigns n (fun i => n i + 1) := by
  exact (unit_principal_value (family_unique_principal n) (family_principal_witness n) t hm).trans (family_standard_sign n)

theorem family_integral_choice {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (hm : MinimalCentralizer e) (a : FamilyAlgebra n) :
    AnalyticallyIntegral (unitData (FamilyAlgebra n)) h a ↔ AnalyticallyIntegral (unitData
      (FamilyAlgebra n)) (familyPrincipal n) a := by
  exact unit_principal_integrality (family_unique_principal n) (family_principal_witness n) t hm a

theorem family_orbit_choice {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (hm : MinimalCentralizer e) (O : Set (FamilyAlgebra n)) :
    AnalyticOrbit (unitData (FamilyAlgebra n)) h O ↔ AnalyticOrbit (unitData (FamilyAlgebra n))
      (familyPrincipal n) O := by
  have he := unit_principal_value (family_unique_principal n) (family_principal_witness n) t hm
  unfold AnalyticOrbit AnalyticallyEven AnalyticallyIntegral
  simp only [he]

theorem family_neutral_analytic_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) :
    AnalyticallyEven (unitData (FamilyAlgebra n)) (familyPrincipal n) h ↔ ∀ i j, 0 < chainCount
      (Matrix.toLin' (e i)) j → (j+1) % 2 = n i % 2 := by
  rw [analytic_equation _ _ (show SemisimpleElement h from neutral_span t), family_neutral_equal]
  apply forall_congr'
  intro i
  rw [show familyPrincipal n i = matrixPrincipal (n i) from rfl, matrix_principal_unit,
    matrix_sign_unit (family_triple_at t i), chain_uniform_parity]

theorem family_orbit_analytic_rows {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    AnalyticOrbit (unitData (FamilyAlgebra n)) (familyPrincipal n) (adjointOrbit (unitData
      (FamilyAlgebra n)) x) ↔ ∀ i j, 0 < chainCount (Matrix.toLin' (x i)) j → (j+1) % 2 = n i %
      2 := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  rw [unit_orbit_neutral_spec (family_principal_generators n) r,
    family_neutral_equal (familyPrincipal n) h]
  apply forall_congr'
  intro i
  change neutralExp (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (h i) =
    neutralExp (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (matrixPrincipal (n i)) ↔ _
  rw [matrix_principal_unit,
    matrix_sign_unit (family_triple_at r.1 i) (n i + 1),
    chain_uniform_parity (Matrix.toLin' (x i)) (n i)]

theorem family_orbit_analytic_components {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) :
    AnalyticOrbit (unitData (FamilyAlgebra n)) (familyPrincipal n) (adjointOrbit (unitData
      (FamilyAlgebra n)) x) ↔ ∀ i, AnalyticOrbit (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ))
      (matrixPrincipal (n i)) (adjointOrbit (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (x i))
      := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  refine (unit_orbit_neutral_spec (family_principal_generators n) r).trans ?_
  refine (family_neutral_equal (familyPrincipal n) h).trans ?_
  apply forall_congr'
  intro i
  have ri : Represents (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (adjointOrbit (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (x i)) (h i) (x i) (f i) :=
    ⟨family_triple_at r.1 i, rfl⟩
  exact (unit_orbit_neutral_spec (matrix_principal_generators (n := n i)) ri).symm

theorem family_quotient_choice {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (hm : MinimalCentralizer e) (N : Subgroup (FamilyAlgebra
    n)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd : IsDiscrete (N : Set
    (FamilyAlgebra n)ˣ)) (O : Set (FamilyAlgebra n)) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) N hN hd) h O ↔ AnalyticOrbit
      (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n) O := by
  have he := unit_principal_value (family_unique_principal n) (family_principal_witness n) t hm
  have hq : neutralExp (quotientData (unitData (FamilyAlgebra n)) N hN hd) h =
      neutralExp (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n) :=
    congrArg (QuotientGroup.mk' N) he
  unfold AnalyticOrbit AnalyticallyEven AnalyticallyIntegral
  simp only [hq]

theorem family_quotient_integral_components {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (N
    : Subgroup (FamilyAlgebra n)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd :
    IsDiscrete (N : Set (FamilyAlgebra n)ˣ)) (x : FamilyAlgebra n) :
    AnalyticallyIntegral (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n)
      x ↔ SemisimpleElement x ∧ familyUnits n (fun i => periodDefect (unitData (Matrix (Fin (n
      i)) (Fin (n i)) ℂ)) (matrixPrincipal (n i)) (x i)) ∈ N := by
  refine (quotient_integral_iff (unitData (FamilyAlgebra n)) N hN hd
    (familyPrincipal n) x).trans ?_
  have hp : periodDefect (unitData (FamilyAlgebra n)) (familyPrincipal n) x =
      familyUnits n (fun i => periodDefect
        (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ))
        (matrixPrincipal (n i)) (x i)) := by
    apply (family_unit_coordinates (n := n)).injective
    funext i
    exact (family_period_at i (familyPrincipal n) x).trans (Units.ext rfl)
  rw [hp]

end BMSZ.Counting.Analytic
