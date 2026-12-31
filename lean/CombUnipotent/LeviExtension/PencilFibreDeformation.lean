import CombUnipotent.LeviExtension.PencilResidualDeformation
import CombUnipotent.LeviExtension.PencilFibreInverse
import CombUnipotent.LeviExtension.PencilFibreClosed
import CombUnipotent.LeviExtension.PencilFibreSeparation
import CombUnipotent.LeviExtension.PencilFibreSection

/-! # Two orientations with a common quadratic term -/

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
/-- Two orientations with a common quadratic term -/
theorem pencil_fibre_deformation
    (hl : δ = true → 0 < l)
    (hk : column H.X 1 + (if δ then 1 else 0) = finrank ℂ ↥E)
    (h : ∀ i : Fin l, i.val = 0 → δ = true →
        (A.M i).space.ε = 1 ∧ (A.M i).space.d = 1 ∧ (A.M i).space.gradingSignature = (1,1)) :
    ∃ L Z : End ℂ V, L ∈ Q.p ∧ Z ∈ Q.p ∧ (δ = false → L = 0) ∧
      (δ = true → ∀ W : End ℂ V, L - (-L) ≠ ⁅W,H.X⁆ ∧ -L - L ≠ ⁅W,H.X⁆) ∧
      ∀ B : End ℂ V, B = L ∨ B = -L →
      ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
        (∀ (n : ℕ) (a : ℂ), finrank ℂ (hE.adapted.space.kernelEndPiece y n a) =
          finrank ℂ (Q.kernelEndPiece H.X (n+2) a) +
          (if n = 0 ∧ δ = false then finrank ℂ (Q.kernelEndPiece H.X 0 a) else 0)) ∧
        ∀ z : ℂ, z ≠ 0 → ∃ g : G, H.X + z • B + z ^ 2 • Z = total hE s g z y := by
  obtain ⟨Y, Zrow, hY, hZ, hy, hf⟩ := pencil_residual_deformation H δ h
  refine ⟨H.e.conj (sumMap Y), H.e.conj (sumMap Zrow), hY, hZ,
    pencil_fibre_closed H Y δ hy, pencil_fibre_separation H Y δ hl hy, ?_⟩
  intro B hB
  rcases hB with rfl | rfl
  · exact pencil_fibre_section H δ hE s Y Zrow hl hk hY hZ
      (fun z hz i => (hf z hz i).1)
  · rw [← pencil_fibre_inverse H Y]
    have hYneg : H.e.conj (sumMap (fun i => -Y i)) ∈ Q.p := by
      rw [pencil_fibre_inverse H Y]
      exact Q.p.neg_mem hY
    exact pencil_fibre_section H δ hE s (fun i => -Y i) Zrow hl hk hYneg hZ
      (fun z hz i => (hf z hz i).2)

end BMSZ.Theory.LeviExtension.Effective
