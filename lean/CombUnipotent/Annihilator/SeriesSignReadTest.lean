import CombUnipotent.Annihilator.SeriesSignCube
import CombUnipotent.Annihilator.SeriesSignTest
import CombUnipotent.Annihilator.SeriesSignExtract

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {ι κ V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

/-- Project a linear test with a known finite sign expansion. -/
theorem cube_read_test (A : Finset ι)
    (T : (ι → Bool) → V →ₗ[ℂ] ℂ)
    (x : V)
    (u : Finset κ)
    (F : κ → Finset ι)
    (w : κ → ℂ)
    (h : ∀ s, T s x = ∑ k ∈ u, w k * cubeWord (F k) s) :
    cubeTest A T x = ∑ k ∈ u, if A = F k then w k else 0 := by
  rw [cube_test]
  have hfun : (fun s ↦ T s x) = fun s ↦ ∑ k ∈ u, w k * cubeWord (F k) s := funext h
  rw [hfun, cube_extract]

end BMSZ.Counting.Continuation.AV.Packet
