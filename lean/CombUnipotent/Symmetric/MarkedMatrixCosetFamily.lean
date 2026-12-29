import CombUnipotent.Symmetric.MarkedMatrixCosetTests

/-! # Reading a matrix family at every translate and changing the origin -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module FiniteIrrep _root_.BMSZ.Counting.Symmetric.Marked.Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n) {G : Type} [Group G] (ρ : G →* V ≃ₗ[ℂ] V)
variable [TopologicalSpace G] (φ : G →* ℂ) (K : Subgroup G)
  (w : Fin n → ℤ) {x : Marked n} {u : Bool} (e : x.motions u → lineGroup B ρ)
  (z : lineGroup B ρ) (c : ℂ)

theorem matrixCoset_iff (Γ : WeightCoset B a w → IrrepClasses (lineGroup B ρ)) :
    MatrixCosetFamily B a ρ φ K w e z c Γ ↔
      ClassFamily B e (tensorFactor B ρ a) (matrixShift ρ φ K B a w) z c
        (fun ν ↦ Γ (cosetChart B a w ν)) :=
  (cosetFamily_iff B a w (cosetTensorTest B a ρ) (cosetMatrixTest B a ρ φ K e z c) Γ).trans
    (matrixGrid_iff B a ρ φ K w e z c _)

def matrixCosetEquiv :
    {Γ // MatrixCosetFamily B a ρ φ K w e z c Γ} ≃
      {γ // ClassFamily B e (tensorFactor B ρ a) (matrixShift ρ φ K B a w) z c γ} :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (cosetChart B a w).symm (Equiv.refl _))
    (matrixCoset_iff B a ρ φ K w e z c)

theorem matrixCosetEquiv_apply (Γ : {Γ // MatrixCosetFamily B a ρ φ K w e z c Γ})
    (ν : Fin n → ℤ) :
    (matrixCosetEquiv B a ρ φ K w e z c Γ).val ν = Γ.val (cosetChart B a w ν) := rfl

theorem matrixCosetEquiv_symm
    (γ : {γ // ClassFamily B e (tensorFactor B ρ a) (matrixShift ρ φ K B a w) z c γ})
    (μ : WeightCoset B a w) :
    ((matrixCosetEquiv B a ρ φ K w e z c).symm γ).val μ =
      γ.val ((cosetChart B a w).symm μ) := rfl

theorem matrixFamily_rebase (b : Fin n → ℤ)
    (γ : (Fin n → ℤ) → IrrepClasses (lineGroup B ρ)) :
    ClassFamily B e (tensorFactor B ρ a) (matrixShift ρ φ K B a (translateWeight w b))
      z c (fun ν ↦ γ (b + ν)) ↔
      ClassFamily B e (tensorFactor B ρ a) (matrixShift ρ φ K B a w) z c γ :=
  (matrixGrid_iff B a ρ φ K (translateWeight w b) e z c _).symm.trans
    ((gridFamily_origin B a w (cosetTensorTest B a ρ)
      (cosetMatrixTest B a ρ φ K e z c) b γ).trans (matrixGrid_iff B a ρ φ K w e z c γ))

end BMSZ.Counting.Symmetric.Marked.Cartan
