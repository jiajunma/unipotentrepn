import CombUnipotent.LeviExtension.PencilFibreTest
import CombUnipotent.LeviExtension.PencilWittEntry
import CombUnipotent.LeviExtension.PencilFibreKernel

/-! # Lift component fibre conditions to the product -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (D N : ∀ i, End ℂ (W i)) (n : ℕ) (a : ℂ)

/-- Lift component fibre conditions to the product. -/
theorem pencil_fibre_lift (v : ∀ i, W i) (h : ∀ i, v i ∈ pencilFibreKernel (D i) (N i) n a) :
    v ∈ pencilFibreKernel (sumMap D) (sumMap N) n a := by
  have hi : ∀ i, N i (v i) = 0 ∧ D i (v i) = a • v i ∧ ∃ u, (N i ^ n) u = v i :=
    fun i => (pencil_fibre_test (D i) (N i) n a (v i)).mp (h i)
  choose u hu using fun i => (hi i).2.2
  apply (pencil_fibre_test (sumMap D) (sumMap N) n a v).mpr
  refine ⟨?_, ?_, ?_⟩
  · funext i
    change N i (v i) = 0
    exact (hi i).1
  · funext i
    change D i (v i) = a • v i
    exact (hi i).2.1
  · refine ⟨u, ?_⟩
    funext i
    rw [pencil_witt_entry N n u i]
    exact hu i

end BMSZ.Theory.LeviExtension.Effective
