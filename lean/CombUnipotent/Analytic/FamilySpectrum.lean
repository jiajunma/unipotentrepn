import CombUnipotent.Analytic.FamilyExponential
import CombUnipotent.Analytic.FamilyGeometry
import CombUnipotent.Analytic.MatrixRowSpectrum
import CombUnipotent.Analytic.UnitOrbitGeometry
import CombUnipotent.Analytic.Spectrum

/-! # Weight vectors, neutral sign tuples and intrinsic multiplicities -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_eigen_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (h : FamilyAlgebra n)
    (z : ℂ) :
    (∃ v : FamilyAlgebra n, v ≠ 0 ∧ ⁅h, v⁆ = z • v) ↔ ∃ i, ∃ w : Matrix (Fin (n i)) (Fin (n i))
      ℂ, w ≠ 0 ∧ ⁅h i, w⁆ = z • w := by
  constructor
  · rintro ⟨v, hv, hcomm⟩
    have hi : ∃ i, v i ≠ 0 := by
      by_contra hni
      apply hv
      funext i
      by_contra hvi
      exact hni ⟨i, hvi⟩
    obtain ⟨i, hi⟩ := hi
    exact ⟨i, v i, hi, congrFun hcomm i⟩
  · rintro ⟨i, w, hw, hcomm⟩
    refine ⟨(LinearMap.single ℂ (fun j => Matrix (Fin (n j)) (Fin (n j)) ℂ) i) w, ?_,
      (family_single_eigen i h w z).mpr hcomm⟩
    intro hv
    apply hw
    have hwi := congrFun hv i
    simpa using hwi

theorem family_neutral_equal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (p h :
    FamilyAlgebra n) :
    neutralExp (unitData (FamilyAlgebra n)) h = neutralExp (unitData (FamilyAlgebra n)) p ↔ ∀ i,
      neutralExp (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (h i) = neutralExp (unitData
      (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (p i) := by
  constructor
  · intro hEq i
    have h' := congrArg (fun u => familyUnitAt n i u) hEq
    simpa only [family_neutral_at] using h'
  · intro hEq
    apply (family_unit_coordinates (n := n)).injective
    funext i
    simpa only [family_neutral_at] using hEq i

theorem family_eigenspace_count {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (i : ι) (z : ℂ) :
    finrank ℂ (Module.End.eigenspace (Matrix.toLin' (familyUnitAt n i (neutralExp (unitData
      (FamilyAlgebra n)) h)).val) z) = chainSignSize (Matrix.toLin' (e i)) z := by
  rw [family_neutral_at i h]
  exact matrix_sign_dimension (family_triple_at t i) z

theorem family_central_sign_at {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (i : ι) :
    familyUnitAt n i (neutralExp (unitData (FamilyAlgebra n)) h) ∈ Subgroup.center (Matrix (Fin
      (n i)) (Fin (n i)) ℂ)ˣ ↔ chainUniform (Matrix.toLin' (e i)) 1 ∨ chainUniform
      (Matrix.toLin' (e i)) (-1) := by
  rw [family_neutral_at i h, unit_central_neutral (family_triple_at t i),
    matrix_sign_even (family_triple_at t i)]

theorem family_defect_equal {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (p h x :
    FamilyAlgebra n) :
    neutralDefect (unitData (FamilyAlgebra n)) p h = neutralDefect (unitData (FamilyAlgebra n))
      p x ↔ ∀ i, neutralDefect (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (p i) (h i) =
      neutralDefect (unitData (Matrix (Fin (n i)) (Fin (n i)) ℂ)) (p i) (x i) := by
  constructor
  · intro h_eq i
    have h' := congrArg (familyUnitAt n i) h_eq
    simpa only [family_neutral_defect_at] using h'
  · intro h_coords
    apply (family_unit_coordinates (n := n)).injective
    funext i
    simpa only [family_neutral_defect_at] using h_coords i

end BMSZ.Counting.Analytic
