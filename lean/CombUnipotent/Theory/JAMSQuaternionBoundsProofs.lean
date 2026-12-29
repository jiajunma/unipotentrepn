import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Tactic.Linarith

/-! # Compact unitary subsets and skew exponentials -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix

theorem quaternion_real_sum {m : ℕ} (f : Fin m → Quaternion ℝ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  let r : Quaternion ℝ →+ ℝ :=
    { toFun := fun q : Quaternion ℝ ↦ q.re
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact map_sum r f Finset.univ

theorem compact_matrix_box {ι A : Type} [TopologicalSpace A] {s : Set A} (h : IsCompact s) :
    IsCompact {x : Matrix ι ι A | ∀ i j, x i j ∈ s} := by
  have hr : IsCompact {f : ι → A | ∀ j, f j ∈ s} :=
    isCompact_pi_infinite (s := fun _ : ι ↦ s) (fun _ ↦ h)
  have hm : IsCompact {x : ι → ι → A | ∀ i j, x i j ∈ s} :=
    isCompact_pi_infinite (s := fun _ : ι ↦ {f : ι → A | ∀ j, f j ∈ s}) (fun _ ↦ hr)
  exact hm

theorem compact_unitary_subset {R : Type} [Monoid R] [StarMul R] [TopologicalSpace R]
    [T1Space R] [ContinuousStar R] [ContinuousMul R] (s : Set R) (hs : IsCompact s)
    (h : ∀ A ∈ unitary R, A ∈ s) :
    CompactSpace (unitary R) := by
  apply isCompact_iff_compactSpace.mp
  exact hs.of_isClosed_subset (by apply isClosed_unitary) (fun {A} hA => h A hA)

end BMSZ.Theory.Paper.JAMS.Minimal
