import CombUnipotent.Theory.JAMSHighestVector

/-! # The finite-dimensional obstruction inside an arbitrary special action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest

open Orbit Quadratic

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {X : Fin n → Fin n → Module.End ℂ V}

theorem restricted_relations (hr : Relations X) (S : Submodule ℂ V)
    (hp : ∀ i j, ∀ v ∈ S, X i j v ∈ S) :
    Relations (fun i j ↦ (X i j).restrict (hp i j)) := by
  intro a b i j
  have ht := hr a b i j
  have hz : ∀ v ∈ S, (0 : Module.End ℂ V) v ∈ S := fun _ _ ↦ S.zero_mem
  split_ifs at ht ⊢
  · exact restrict_equation S _ _ _ _ (hp a b) (hp i j) (hp a j) (hp i b) ht
  · exact restrict_equation S _ _ _ _ (hp a b) (hp i j) (hp a j) hz ht
  · exact restrict_equation S _ _ _ _ (hp a b) (hp i j) hz (hp i b) ht
  · exact restrict_equation S _ _ _ _ (hp a b) (hp i j) hz hz ht

/-- A trace-zero system of matrix units with a fixed quadratic scalar.
The finite-dimensionality hypothesis concerns only the given subspace. -/
theorem subspace_nonnegative (hr : Relations X) (hz : (∑ i, X i i) = 0)
    (a : ℂ) (ha : ∀ v, (∑ i, ∑ j, X i j (X j i v)) = a • v)
    (S : Submodule ℂ V) (hne : S ≠ ⊥) [FiniteDimensional ℂ S]
    (hp : ∀ i j, ∀ v ∈ S, X i j v ∈ S) : 0 ≤ a.re := by
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  let Y := fun i j ↦ (X i j).restrict (hp i j)
  have hy : Relations Y := restricted_relations hr S hp
  obtain ⟨μ, w, hw⟩ := highest_vector hy
  have ht : ∑ k, Y k k w = 0 :=
    trace_restrict (fun k ↦ X k k) S (fun k ↦ hp k k)
      (trace_vector (fun k ↦ X k k) hz) w
  have hq : (∑ i, ∑ j, Y i j (Y j i w)) = a • w := by
    apply Subtype.ext
    change S.subtype (∑ i, ∑ j, Y i j (Y j i w)) = a • (w : V)
    simp only [map_sum]
    exact ha w
  rw [two_scalars w hw.1 a (eigenvalue μ) (hq.symm.trans (highest_scalar hy hw))]
  exact highest_nonnegative hy hw ht

theorem finite_piece_length {xs : DualPart} (hs : xs.sum = n) (hp : ∀ x ∈ xs, 0 < x)
    {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hd : Family.Killed (linearValues xs) d)
    (hf : FinitePiece d) : xs.length ≤ 1 := by
  obtain ⟨S, hn, hfin, hstable⟩ := hf
  have hpos := subspace_nonnegative (generator_relations d) (diagonal_zero hs hd)
    _ (casimir_action hs hd) S hn (fun i j ↦ hstable (entry i j))
  by_contra! h
  exact (scalar_negative hs hp h).not_ge hpos

end BMSZ.Theory.Paper.JAMS.Highest
