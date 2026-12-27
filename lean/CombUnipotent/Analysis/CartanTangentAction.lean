import CombUnipotent.Analysis.CartanTangentHaar
import CombUnipotent.Analysis.CartanTangentChart

/-! # Diagonal action on the real root basis -/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix Set

variable {R : Signature} {m : ℕ} {G B : Type*} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] {K : Subgroup G}

open Real

/-- Right multiplication by the axis on matrix representatives
moves to left multiplication by weighting the frame coordinates. -/
def action (R : Signature) (m : ℕ) (t : Coord R.rank) (v : Space R m) : Space R m
  | .inl (.inl (.inl a)) => exp (R.rootVal t a) * v (.inl (.inl (.inl a)))
  | .inl (.inl (.inr a)) => exp (-(R.rootVal t a)) * v (.inl (.inl (.inr a)))
  | i => v i

def Frame.Scales (T : Frame R m K B) (a : Coord R.rank → G) : Prop :=
  ∀ t w, T.Φ w * T.ρ (a t) = T.ρ (a t) * T.Φ (action R m t w)

theorem action_column (R : Signature) (m : ℕ) (t : Coord R.rank) (v : Space R m) (z : Fin m → ℝ) :
    action R m t (leftColumn R m 0 v z) = leftColumn R m t v z := by
  have h₀ (a : R.Positive) : R.rootVal 0 a = 0 := map_zero (R.rootLin a)
  funext i
  rcases i with (((a|a)|j)|i) <;> simp [action,leftColumn,h₀] <;> ring

theorem Frame.Scales.shift {T : Frame R m K B} {a : Coord R.rank → G}
    (ha : T.Scales a) (t : Coord R.rank) (u : Space R m) (z : Fin m → ℝ) :
    T.Φ (leftColumn R m 0 u z) * T.ρ (a t) =
      T.ρ (a t) * T.Φ (leftColumn R m t u z) := by
  rw [ha,action_column]

end BMSZ.Analysis.Polar.Tangent
