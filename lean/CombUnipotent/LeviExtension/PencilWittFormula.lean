import CombUnipotent.LeviExtension.PencilOrbitFormula
import CombUnipotent.LeviExtension.PencilWittResidual
import CombUnipotent.LeviExtension.PencilWittScaling
import CombUnipotent.LeviExtension.PencilWittMatrix

/-! # One middle point for a graded family of row pencils -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y Z : ∀ i, End ℂ (A.row i))
    {U W : Fin l → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (U i)] [∀ i, FiniteDimensional ℂ (W i)]
    (D : ∀ i, End ℂ (U i)) (R N : ∀ i, End ℂ (W i))
    {E : Submodule ℂ V} (hE : Isotropic Q E)
    {G : Type} [Group G] (s : Cover G Q)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- One middle point for a graded family of row pencils -/
theorem pencil_witt_formula
    (hk : finrank ℂ (∀ i, U i) = finrank ℂ ↥E)
    (hn : ∀ i, IsNilpotent (N i))
    (hy : H.e.conj (sumMap Y) ∈ Q.p) (hz : H.e.conj (sumMap Z) ∈ Q.p)
    (hf : ∀ z : ℂ, z ≠ 0 → ∀ i, ∃ F : ((U i × U i) × W i) ≃ₗ[ℂ] A.row i, (∀ a b w, (shift i.val + z • Y i + z ^ 2 • Z i : End ℂ (A.row i)) (F ((a,b),w)) = F ((z • a,(-z) • b),N i w)) ∧ ∀ a b w, diag (A.M i).space i.val (F ((a,b),w)) = F ((D i b,D i a),R i w)) :
    ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
      (∃ r : (∀ i, W i) ≃ₗ[ℂ] ↥(middle Q E),
       (∀ w, hE.adapted.space.S (r w) = r (sumMap R w)) ∧
        ∀ w, y (r w) = r (sumMap N w)) ∧
      ∀ z : ℂ, z ≠ 0 → ∃ g : G, H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z) = total hE s g z y := by
  refine pencil_orbit_formula (U := ∀ i, U i) (W := ∀ i, W i) hE s
    (fun z : ℂ => H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z))
    (sumMap D) (sumMap R) (sumMap N) hk (pencil_witt_residual N hn) ?_ ?_
  · intro z _hne
    exact pencil_witt_scaling H Y Z z hy hz
  · intro z hz
    exact pencil_witt_matrix H Y Z z D R N (hf z hz)

end BMSZ.Theory.LeviExtension.Effective
