import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The level of a real inner product functional is convex. -/
theorem real_inner_level_convex (x : V) (z : V) : Convex ℝ {v : V | inner ℝ v z = inner ℝ x z} := by
  intro u hu w hw a b ha hb hab
  change inner ℝ u z = inner ℝ x z at hu
  change inner ℝ w z = inner ℝ x z at hw
  change inner ℝ (a • u + b • w) z = inner ℝ x z
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hu, hw, ← add_mul, hab, one_mul]

end BMSZ.Theory.Paper.JAMS
