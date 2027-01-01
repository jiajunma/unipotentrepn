import CombUnipotent.Unitary.UFMeanSplit
import CombUnipotent.Unitary.UFMeanScalar
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Subadditivity and positive homogeneity give a convex residual condition. -/
theorem compact_residual_convex (p : V → ℝ) (had : ∀ u v, p (u+v) ≤ p u + p v) (hs : ∀ (a : ℝ) (v : V), 0 ≤ a → p (a • v) = a * p v) (u : V) (C E : ℝ) : Convex ℝ (compactResidual p u C E) := by
  intro x hx y hy a b ha hb hab
  change p ((a • x + b • y).2 - (a • x + b • y).1 • u) ≤
    (a • x + b • y).1 * C + E
  rw [compact_residual_split x y u a b]
  calc
    p (a • (x.2 - x.1 • u) + b • (y.2 - y.1 • u)) ≤
        p (a • (x.2 - x.1 • u)) + p (b • (y.2 - y.1 • u)) := had _ _
    _ = a * p (x.2 - x.1 • u) + b * p (y.2 - y.1 • u) := by
      rw [hs a (x.2 - x.1 • u) ha, hs b (y.2 - y.1 • u) hb]
    _ ≤ (a * x.1 + b * y.1) * C + E :=
      compact_residual_scalar _ _ _ _ _ _ hx hy a b ha hb hab
    _ = (a • x + b • y).1 * C + E := by
      simp [smul_eq_mul]

end BMSZ.Theory.Paper.JAMS
