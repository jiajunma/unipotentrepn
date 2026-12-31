import CombUnipotent.LeviExtension.PencilFibreSplit
import CombUnipotent.LeviExtension.PencilFibreKernel

/-! # A fibre-splitting equivalence identifies the two finranks -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (D N : ∀ i, End ℂ (W i)) (n : ℕ) (a : ℂ)

/-- A fibre-splitting equivalence identifies the two finranks. -/
theorem pencil_fibre_sum {ι : Type} [Fintype ι] {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (D N : ∀ i, End ℂ (W i)) (n : ℕ) (a : ℂ) :
    finrank ℂ (pencilFibreKernel (sumMap D) (sumMap N) n a) =
      ∑ i, finrank ℂ (pencilFibreKernel (D i) (N i) n a) := by
  obtain ⟨r⟩ := pencil_fibre_split D N n a
  rw [r.finrank_eq, Module.finrank_pi_fintype]

end BMSZ.Theory.LeviExtension.Effective
