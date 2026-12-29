import CombUnipotent.Analytic.FamilyExponential
import CombUnipotent.Analytic.FamilyGeometry
import CombUnipotent.Analytic.MatrixRowSpectrum
import CombUnipotent.Analytic.UnitOrbitGeometry
import CombUnipotent.Analytic.Spectrum

/-! # Detecting scalar action and evenness on the individual factors -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_even_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (h : FamilyAlgebra n)
    :
    EvenWeights h ↔ ∀ i, EvenWeights (h i) := by
  constructor
  · intro hh i
    apply (even_weight_vectors (h i)).mpr
    intro w hw z hwz
    apply (even_weight_vectors h).mp hh
      ((LinearMap.single ℂ (fun j => Matrix (Fin (n j)) (Fin (n j)) ℂ) i) w)
      _ z ((family_single_eigen i h w z).mpr hwz)
    intro heq
    apply hw
    simpa using congrFun heq i
  · intro hh
    apply (even_weight_vectors h).mpr
    intro v hv z hvz
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hall
      apply hv
      funext i
      exact hall i
    apply (even_weight_vectors (h i)).mp (hh i) (v i) hi z
    exact congrFun hvz i

theorem family_sign_test {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) (k : ι → ℕ) :
    neutralExp (unitData (FamilyAlgebra n)) h = familySigns n k ↔ ∀ i, chainUniform
      (Matrix.toLin' (e i)) ((-1 : ℂ)^(k i)) := by
  constructor
  · intro he i
    apply (matrix_sign_unit (family_triple_at t i) (k i)).mp
    have hi := congrArg (familyUnitAt n i) he
    rw [family_neutral_at i h] at hi
    exact hi.trans (Units.ext rfl)
  · intro hs
    apply (family_unit_coordinates (n := n)).injective
    funext i
    change familyUnitAt n i (neutralExp (unitData (FamilyAlgebra n)) h) =
      familyUnitAt n i (familySigns n k)
    rw [family_neutral_at i h]
    exact ((matrix_sign_unit (family_triple_at t i) (k i)).mpr (hs i)).trans
      (Units.ext rfl)

theorem family_relative_sign {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {h e f :
    FamilyAlgebra n} (t : Triple h e f) {k : ι → ℕ} (hs : ∀ i, chainUniform (Matrix.toLin' (e i))
    ((-1 : ℂ)^(k i))) :
    neutralDefect (unitData (FamilyAlgebra n)) (familyPrincipal n) h = familySigns n k *
      (familySigns n (fun i => n i + 1))⁻¹ := by
  have he : neutralExp (unitData (FamilyAlgebra n)) h = familySigns n k := by
    apply (family_unit_coordinates (n := n)).injective
    funext i
    change familyUnitAt n i (neutralExp (unitData (FamilyAlgebra n)) h) =
      familyUnitAt n i (familySigns n k)
    rw [family_neutral_at i h]
    exact ((matrix_sign_unit (family_triple_at t i) (k i)).mpr (hs i)).trans
      (Units.ext rfl)
  unfold neutralDefect
  rw [he, family_standard_sign n]

end BMSZ.Counting.Analytic
