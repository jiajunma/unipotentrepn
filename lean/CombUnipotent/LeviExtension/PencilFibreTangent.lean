import CombUnipotent.LeviExtension.PencilResidualFixed
import CombUnipotent.LeviExtension.PencilFibreNonzero
import CombUnipotent.LeviExtension.PencilFibreWitness
import CombUnipotent.LeviExtension.PencilFibreDeformation

/-! # Signed punctured sections at a given operator -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {κ : Kind} (δ : Bool)
    {E : Submodule ℂ V} (hE : Isotropic Q E)
    {G : Type} [Group G] (s : Cover G Q)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Signed punctured sections at a given operator -/
theorem pencil_fibre_tangent
    (hr : RowType Q κ 0) (ht : T ∈ Q.p) (hn : IsNilpotent T) (hf : Fits Q T D)
    (hk : column T 1 + (if δ then 1 else 0) = finrank ℂ ↥E)
    (hs : δ = true → Q.ε = 1 ∧ Q.d = 1 ∧ SYD.value D.unmark 0 = (1,1)) :
    ∃ L Z : End ℂ V, L ∈ Q.p ∧ Z ∈ Q.p ∧ (δ = false → L = 0) ∧
      (δ = true → ∀ W : End ℂ V, L - (-L) ≠ ⁅W,T⁆ ∧ -L - L ≠ ⁅W,T⁆) ∧
      ∀ B : End ℂ V, B = L ∨ B = -L →
      ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
        (∀ (n : ℕ) (a : ℂ), finrank ℂ (hE.adapted.space.kernelEndPiece y n a) =
          finrank ℂ (Q.kernelEndPiece T (n+2) a) +
          (if n = 0 ∧ δ = false then finrank ℂ (Q.kernelEndPiece T 0 a) else 0)) ∧
        ∀ z : ℂ, z ≠ 0 → ∃ g : G, T + z • B + z ^ 2 • Z = total hE s g z y := by
  obtain ⟨A, -, H, hT⟩ := pencil_residual_fixed hr ht hn hf
  subst T
  have hl : δ = true → 0 < D.unmark.length := by
    intro hδ
    exact pencil_fibre_nonzero (D := D) (hs hδ).2.2
  apply pencil_fibre_deformation H δ hE s hl hk
  intro i hi hδ
  exact pencil_fibre_witness H hf (hs hδ).1 (hs hδ).2.1 (hs hδ).2.2 i hi

end BMSZ.Theory.LeviExtension.Effective
