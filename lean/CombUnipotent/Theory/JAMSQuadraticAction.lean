import CombUnipotent.Theory.JAMSFinitePiece
import CombUnipotent.Theory.JAMSQuadraticScalar
import CombUnipotent.Theory.JAMSNeutralSquare
import CombUnipotent.Theory.JAMSScalarAction

/-! # Matrix unit relations and the two scalar equations on a special action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest

open Orbit Quadratic UniversalEnvelopingAlgebra

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The commutator convention of the defining representation. -/
def Relations (X : Fin n → Fin n → Module.End ℂ V) : Prop :=
  ∀ a b i j, X a b * X i j - X i j * X a b =
    (if b = i then X a j else 0) - (if j = a then X i b else 0)

theorem generator_relations (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) :
    Relations (fun i j ↦ d (generator i j)) := by
  intro a b i j
  have h := congrArg d (generator_bracket a b i j)
  rw [map_sub, map_mul, map_mul, map_sub] at h
  split_ifs at * <;> simpa only [map_zero] using h

variable {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} {xs : DualPart}

theorem diagonal_zero (hs : xs.sum = n) (hd : Family.Killed (linearValues xs) d) :
    (∑ i : Fin n, d (generator i i)) = 0 := by
  unfold generator
  rw [← map_sum, ← map_sum, diagonal_expansion]
  apply LinearMap.ext
  exact SplitCenter.killed_scalar_generator hd _ (SplitCenter.identity_in_kernel hs _ rfl)

theorem casimir_action (hs : xs.sum = n) (hd : Family.Killed (linearValues xs) d)
    (v : V) :
    (∑ i : Fin n, ∑ j : Fin n, d (generator i j) (d (generator j i) v)) =
      scalar n (linearValues xs) • v := by
  have h := quadratic_scalar (l := linearValues xs) ((SplitCenter.neutral_length xs).trans hs) hd v
  simp only [casimir, map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply] at h
  exact h

theorem scalar_negative (hs : xs.sum = n) (hp : ∀ x ∈ xs, 0 < x)
    (hl : 2 ≤ xs.length) : (scalar n (linearValues xs)).re < 0 :=
  NeutralSquare.scalar_sign _ _ (neutral_square_lt hs hp hl)

end BMSZ.Theory.Paper.JAMS.Highest
