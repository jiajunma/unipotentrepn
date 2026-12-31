import CombUnipotent.LeviExtension.PencilFibreTest
import CombUnipotent.LeviExtension.PencilWittEntry
import CombUnipotent.LeviExtension.PencilFibreKernel

/-! # Projecting pencil-fibre kernel membership gives the three componentwise conditions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (D N : ∀ i, End ℂ (W i)) (n : ℕ) (a : ℂ)

/-- Projecting pencil-fibre kernel membership gives the three componentwise conditions. -/
theorem pencil_fibre_projection (v : ∀ i, W i)
    (h : v ∈ pencilFibreKernel (sumMap D) (sumMap N) n a) (i : ι) :
    v i ∈ pencilFibreKernel (D i) (N i) n a := by
  obtain ⟨hNsum, hDsum, hlift⟩ :=
    (pencil_fibre_test (sumMap D) (sumMap N) n a v).mp h
  have hN : (N i) (v i) = 0 := by
    have hi := congrFun hNsum i
    change (N i) (v i) = 0 at hi
    exact hi
  have hD : (D i) (v i) = a • (v i) := by
    have hi := congrFun hDsum i
    change (D i) (v i) = a • (v i) at hi
    exact hi
  obtain ⟨u, hu⟩ := hlift
  have hu' : (N i ^ n) (u i) = v i := by
    rw [← pencil_witt_entry N n u i]
    exact congrFun hu i
  exact (pencil_fibre_test (D i) (N i) n a (v i)).mpr
    ⟨hN, hD, ⟨u i, hu'⟩⟩

end BMSZ.Theory.LeviExtension.Effective
