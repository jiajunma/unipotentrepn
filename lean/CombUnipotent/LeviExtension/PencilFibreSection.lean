import CombUnipotent.LeviExtension.PencilResidualRealization
import CombUnipotent.LeviExtension.PencilFibreRange
import CombUnipotent.LeviExtension.PencilFibreFixed

/-! # Signed middle of one oriented section -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A) (δ : Bool)
    {E : Submodule ℂ V} (hE : Isotropic Q E)
    {G : Type} [Group G] (s : Cover G Q)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Signed middle of one oriented section -/
theorem pencil_fibre_section
    (Y Z : ∀ i, End ℂ (A.row i)) (hl : δ = true → 0 < l)
    (hk : column H.X 1 + (if δ then 1 else 0) = finrank ℂ ↥E)
    (hy : H.e.conj (sumMap Y) ∈ Q.p) (hz : H.e.conj (sumMap Z) ∈ Q.p)
    (hf : ∀ z : ℂ, z ≠ 0 → ∀ i : Fin l,
      ∃ F : ((pencilResidualRoot A δ i × pencilResidualRoot A δ i) × pencilResidualRow A δ i) ≃ₗ[ℂ] A.row i,
          (∀ a b w, (shift i.val + z • Y i + z ^ 2 • Z i : End ℂ (A.row i)) (F ((a,b),w)) =
             F ((z • a,(-z) • b),pencilStringResidual (pencilColumnLength δ i.val) w)) ∧
          ∀ a b w, diag (A.M i).space i.val (F ((a,b),w)) =
             F ((b,a),pencilColumnSign (A.M i).space (pencilColumnLength δ i.val) w)) :
    ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
        (∀ (n : ℕ) (a : ℂ), finrank ℂ (hE.adapted.space.kernelEndPiece y n a) =
          finrank ℂ (Q.kernelEndPiece H.X (n+2) a) +
          (if n = 0 ∧ δ = false then finrank ℂ (Q.kernelEndPiece H.X 0 a) else 0)) ∧
        ∀ z : ℂ, z ≠ 0 → ∃ g : G, H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z) = total hE s g z y := by
  obtain ⟨y, hy, hnil, ⟨r, hs, hN⟩, htotal⟩ :=
    pencil_residual_realization H δ hE s Y Z
      ((pencil_fibre_range H δ hl).trans hk) hy hz hf
  refine ⟨y, hy, hnil, ?_, htotal⟩
  intro n a
  exact pencil_fibre_fixed H δ hE.adapted.space y r n a hs hN

end BMSZ.Theory.LeviExtension.Effective
