import CombUnipotent.Howe.WeylCartanMoment
import CombUnipotent.Annihilator.LinearMirror

/-! # Unconditional finite tests for every dominant integral shift -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots)

theorem regular_dominant_add_rho {δ : B.Weight} (hi : δ ∈ R.weightGroup)
    (hd : R.DominantWeight δ) : R.RegularWeight (δ+R.rho) := by
  intro a ha e
  have h := add_pos_of_nonneg_of_pos (R.integral_nonneg δ hd ⟨a,ha⟩ (hi a ha))
    (R.rho_pos ⟨a,ha⟩)
  exact h.ne' (congrArg Complex.re e)

open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family

variable {f : Family} {n : ℕ} [Fintype (matrixRoots f n).weyl]
  {δ : (matrixFlag f n).Weight}

theorem finite_test_trace (hi : δ ∈ (matrixRoots f n).weightGroup)
    (hd : (matrixRoots f n).DominantWeight δ) :
    ∃ E : Fibre (matrixData f n).U, (matrixRoots f n).IsSimpleQuotient
        (δ + (matrixRoots f n).rho) E ∧ FiniteDimensional ℂ E.V ∧
      (0 < Module.finrank ℂ E.V) ∧
      ∀ H : (matrixFlag f n).h, ∀ d : ℕ,
        (matrixRoots f n).altMoment (δ + (matrixRoots f n).rho) H d =
          (matrixRoots f n).convolution H d
            (centralMoment (δ + (matrixRoots f n).rho) H) * Module.finrank ℂ E.V := by
  obtain ⟨E,hq⟩ := (matrixRoots f n).simple_exists (δ + (matrixRoots f n).rho)
  have hf := (matrixRoots f n).dominant_finite hq hi hd
  let : Nontrivial E.V := hq.1.1
  exact ⟨E,hq,hf,Module.finrank_pos,finite_normalized hq
    ((matrixRoots f n).regular_dominant_add_rho hi hd)⟩

end Flag.Roots

end BMSZ.Counting.Continuation.AV
