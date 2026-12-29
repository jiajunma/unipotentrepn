import CombUnipotent.Analytic.MatrixQuotientSigns
import CombUnipotent.Analytic.MatrixPrincipalOrbit

/-! # Principal references and the complete quotient dichotomy -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_quotient_integral_choice {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e
    f) (hm : MinimalCentralizer e) (N : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤
    Subgroup.center (Matrix (Fin n) (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n)
    ℂ)ˣ)) (x : Matrix (Fin n) (Fin n) ℂ) :
    AnalyticallyIntegral (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) h x ↔
      AnalyticallyIntegral (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd)
      (matrixPrincipal n) x := by
  have he := unit_principal_value (matrix_unique_principal n) (matrix_principal_witness n) t hm
  have hq : neutralExp (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) h =
      neutralExp (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal n) :=
    congrArg (fun z => QuotientGroup.mk' N z) he
  unfold AnalyticallyIntegral
  rw [hq]

theorem matrix_quotient_orbit_choice {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f)
    (hm : MinimalCentralizer e) (N : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤
    Subgroup.center (Matrix (Fin n) (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n)
    ℂ)ˣ)) (O : Set (Matrix (Fin n) (Fin n) ℂ)) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) h O ↔
      AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd)
      (matrixPrincipal n) O := by
  have he := unit_principal_value (matrix_unique_principal n) (matrix_principal_witness n) t hm
  have hq : neutralExp (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) h = neutralExp (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal n) := congrArg (QuotientGroup.mk' N) he
  unfold AnalyticOrbit AnalyticallyEven AnalyticallyIntegral
  simp only [hq]

theorem matrix_quotient_principal_rows {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e
    f) (hm : MinimalCentralizer e) (N : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤
    Subgroup.center (Matrix (Fin n) (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n)
    ℂ)ˣ)) {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) h (adjointOrbit
      (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ ∃ k : ℕ, chainUniform (Matrix.toLin' X) ((-1 :
      ℂ)^k) ∧ (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ)^k * ((-1 : (Matrix (Fin n) (Fin n)
      ℂ)ˣ)^(n+1))⁻¹ ∈ N := by
  have he := unit_principal_value (matrix_unique_principal n) (matrix_principal_witness n) t hm
  have hq : neutralExp (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) h =
      neutralExp (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal n) :=
    congrArg (QuotientGroup.mk' N) he
  have hchange : AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) h (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔
      AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal n) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) := by
    unfold AnalyticOrbit AnalyticallyEven AnalyticallyIntegral
    simp only [hq]
  exact hchange.trans (matrix_quotient_rows hx N hN hd)

theorem matrix_quotient_dichotomy {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) (N :
    Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (Matrix (Fin n)
    (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n) ℂ)ˣ)) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal
      n) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ ((-1 : (Matrix (Fin n) (Fin n)
      ℂ)ˣ) ∈ N ∧ EvenOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (adjointOrbit (unitData (Matrix
      (Fin n) (Fin n) ℂ)) X)) ∨ ((-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ∉ N ∧ AnalyticOrbit
      (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (adjointOrbit (unitData (Matrix
      (Fin n) (Fin n) ℂ)) X)) := by
  by_cases hs : (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ∈ N
  · simp only [hs, not_true_eq_false, true_and, false_and, or_false]
    exact matrix_signed_quotient_orbit N hN hd hs _
  · simpa [hs] using (matrix_quotient_no_negative hx N hN hd hs)

end BMSZ.Counting.Analytic
