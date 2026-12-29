import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

/-! # Coordinate transport and the two generating paths -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix

theorem lift_matrix_units {G M : Type} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [Monoid M] [TopologicalSpace M] (f : G →* M) (hf : Continuous f) :
    Continuous f.toHomUnits := by
  exact Units.continuous_iff.mpr ⟨hf, hf.comp continuous_inv⟩

theorem image_continuous {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (S : Subgroup G) (p : ℝ → G) (hp : ∀ t, p t ∈ S) (r : S →* H)
    (hr : Continuous r) (h : Continuous p) :
    Continuous (fun t ↦ r ⟨p t, hp t⟩) := by
  exact hr.comp (h.subtype_mk hp)

end BMSZ.Theory.Paper.JAMS.RankTwo
