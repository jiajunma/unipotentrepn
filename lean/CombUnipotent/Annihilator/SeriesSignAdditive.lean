import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Extracting a coefficient commutes with any finite sum. -/
theorem cube_additive (A : Finset ι) (u : Finset κ) (G : κ → (ι → Bool) → ℂ) :
    cubeRead A (fun s ↦ ∑ k ∈ u, G k s) = ∑ k ∈ u, cubeRead A (G k) := by
  classical
  simp only [cubeRead]
  have h :
      (∑ s : ι → Bool, cubeWord A s * (∑ k ∈ u, G k s)) =
        ∑ s : ι → Bool, ∑ k ∈ u, cubeWord A s * G k s := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mul_sum]
  rw [h, Finset.sum_comm, Finset.mul_sum]

end BMSZ.Counting.Continuation.AV.Packet
