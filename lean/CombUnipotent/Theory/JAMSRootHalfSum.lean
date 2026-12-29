import CombUnipotent.Theory.JAMSRootEnumeration

/-! # The half sum of all positive weights in classical coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Module BMSZ.Counting.Continuation.AV
open scoped Classical

theorem rho_eq_slots {f : Family} {n : ℕ} (hc : classicalSize f n) (H : matrixDiagonal f n) :
    (matrixRoots f n).rho H = (2 : ℂ)⁻¹ * ∑ p ∈ classicalSlots f n, (H.val.val p.1 p.1 -
      H.val.val p.2 p.2) := by
  classical
  let S : Finset (Module.Dual ℂ (matrixDiagonal f n)) := (matrixRoots f n).positive
  have he : S = (classicalSlots f n).image
      (fun p : Fin n × Fin n ↦ entryWeight f p.1 p.2) := positive_eq_slots hc
  change (2 : ℂ)⁻¹ * (∑ α ∈ S, α) H = _
  rw [he, LinearMap.sum_apply]
  exact congrArg ((2 : ℂ)⁻¹ * ·)
    (Finset.sum_image (f := fun α : Module.Dual ℂ (matrixDiagonal f n) ↦ α H)
      (slot_weights_inj (f := f) (n := n)))

end BMSZ.Theory.Paper.JAMS.Family
