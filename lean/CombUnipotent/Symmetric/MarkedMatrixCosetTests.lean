import CombUnipotent.Symmetric.MarkedMatrixCosetPoints
import CombUnipotent.Symmetric.MarkedMatrixCosetStep

/-! # Matrix tests indexed by the actual weight coset in Counting Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module FiniteIrrep _root_.BMSZ.Counting.Symmetric.Marked.Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n) {G : Type} [Group G] (ρ : G →* V ≃ₗ[ℂ] V)

/-- The tensor factor for a lattice element is restricted from the complex Cartan. -/
def cosetTensor (b : (lattice B a).Q) : lineGroup B ρ →* ℂ :=
  tensorFactor B ρ a ((latticeEquiv B a).symm b)

theorem cosetTensor_label (β : Fin n → ℤ) :
    cosetTensor B a ρ (latticeEquiv B a β) = tensorFactor B ρ a β := by
  rw [cosetTensor, AddEquiv.symm_apply_apply]

theorem cosetTensor_add (b b' : (lattice B a).Q) :
    cosetTensor B a ρ (b + b') = cosetTensor B a ρ b * cosetTensor B a ρ b' :=
  lattice_tensor_add B a ρ b b'

theorem cosetTensor_zero : cosetTensor B a ρ 0 = 1 :=
  lattice_tensor_zero B a ρ

def cosetTensorTest (b : (lattice B a).Q) (p q : IrrepClasses (lineGroup B ρ)) : Prop :=
  classTensor p q (cosetTensor B a ρ b)

variable [TopologicalSpace G] (φ : G →* ℂ) (K : Subgroup G)
  (w : Fin n → ℤ) {x : Marked n} {u : Bool} (e : x.motions u → lineGroup B ρ)
  (z : lineGroup B ρ) (c : ℂ)

def cosetMatrixTest (μ : (flag B a).Weight) (p : IrrepClasses (lineGroup B ρ)) : Prop :=
  classDerivative B e p ((show Dual ℂ (diagonalLie B) from μ) + matrixDelta ρ φ K B a) ∧ classValue p z c

/-- Translation by every element of the lattice, the differential at every
point of the coset, and the prescribed central value. -/
def MatrixCosetFamily (Γ : WeightCoset B a w → IrrepClasses (lineGroup B ρ)) : Prop :=
  CosetFamily B a w (cosetTensorTest B a ρ) (cosetMatrixTest B a ρ φ K e z c) Γ

theorem matrix_test_label (ν : Fin n → ℤ) (p : IrrepClasses (lineGroup B ρ)) :
    cosetMatrixTest B a ρ φ K e z c (cosetChart B a w ν).val p ↔
      classDerivative B e p (matrixShift ρ φ K B a w ν) ∧ classValue p z c := by
  rw [cosetChart_functional]
  rfl

theorem matrix_test_translate (μ : WeightCoset B a w) (b : (lattice B a).Q)
    (p : IrrepClasses (lineGroup B ρ)) :
    cosetMatrixTest B a ρ φ K e z c (cosetStep B a w μ b).val p ↔
      classDerivative B e p
        (((show Dual ℂ (diagonalLie B) from μ.val) + matrixDelta ρ φ K B a) +
          (show Dual ℂ (diagonalLie B) from b.val)) ∧ classValue p z c := by
  let m : Dual ℂ (diagonalLie B) := μ.val
  let v : Dual ℂ (diagonalLie B) := b.val
  change classDerivative B e p (m + v + matrixDelta ρ φ K B a) ∧ classValue p z c ↔
    classDerivative B e p (m + matrixDelta ρ φ K B a + v) ∧ classValue p z c
  rw [add_right_comm m v]

theorem matrix_central_test (Γ : WeightCoset B a w → IrrepClasses (lineGroup B ρ))
    (hΓ : MatrixCosetFamily B a ρ φ K w e z c Γ) (μ : WeightCoset B a w)
    (P : FiniteIrrep (lineGroup B ρ)) (hP : P.classOf = Γ μ) (v : P.V) :
    P.act z v = c • v :=
  (hΓ.2 μ).2 P hP v

theorem matrixGrid_iff (γ : (Fin n → ℤ) → IrrepClasses (lineGroup B ρ)) :
    GridFamily B a w (cosetTensorTest B a ρ) (cosetMatrixTest B a ρ φ K e z c) γ ↔
      ClassFamily B e (tensorFactor B ρ a) (matrixShift ρ φ K B a w) z c γ := by
  unfold GridFamily cosetTensorTest cosetMatrixTest ClassFamily matrixShift
  simp only [cosetTensor_label, forall_and]

end BMSZ.Counting.Symmetric.Marked.Cartan
