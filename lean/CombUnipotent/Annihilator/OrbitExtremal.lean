import CombUnipotent.Annihilator.OrbitElimination
import CombUnipotent.Annihilator.OrbitPartition
import CombUnipotent.Annihilator.Invariant

/-!
# Eliminating all orbits below an extremal character

Invariance recovers the full leading orbit inside the finite
support. The remaining assumption is the existence of the
extremal modules and the decreasing function.
-/

namespace BMSZ.Counting.Continuation.AV.Tensors

open Wall Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}

theorem orbitCharacters_of_extremal (T : Tensors Q) (height : Q.Q → ℕ)
    (h : ∀ δ : Q.Q, ∃ f : T.F, (T.weights f).count δ = 1 ∧
      ∀ β ∈ T.weights f, (¬ ∃ w : R.weyl, Q.linear w δ = β) → height β < height δ) :
    OrbitCharacters T := by
  have hone (δ : Q.Q) : Q.linear (1 : R.weyl) δ = δ := rfl
  have hmul (u w : R.weyl) (δ : Q.Q) :
      Q.linear (u * w) δ = Q.linear u (Q.linear w δ) := rfl
  have hinv (w : R.weyl) (δ : Q.Q) : Q.linear w⁻¹ (Q.linear w δ) = δ := by
    rw [← hmul, inv_mul_cancel, hone]
  have hinj (w : R.weyl) : Function.Injective (Q.linear w) := by
    intro x y hxy
    simpa only [hinv] using congrArg (Q.linear w⁻¹) hxy
  have hcount (f : T.F) (w : R.weyl) (δ : Q.Q) :
      (T.weights f).count δ = (T.weights f).count (Q.linear w δ) := by
    have hc := Multiset.count_map_eq_count' (Q.linear w) (T.weights f) (hinj w) δ
    rw [T.invariantCharacters w f] at hc
    exact hc.symm
  choose F hF hlower using h
  -- Each orbit lies in the finite support of its chosen character.
  let o (δ : Q.Q) : Finset Q.Q :=
    (T.weights (F δ)).toFinset.filter fun β ↦ ∃ w : R.weyl, Q.linear w δ = β
  have ho (δ β : Q.Q) : β ∈ o δ ↔ ∃ w : R.weyl, Q.linear w δ = β := by
    change β ∈ (T.weights (F δ)).toFinset.filter
      (fun γ ↦ ∃ w : R.weyl, Q.linear w δ = γ) ↔ _
    rw [Finset.mem_filter, Multiset.mem_toFinset]
    refine ⟨And.right, fun hb ↦ ⟨?_, hb⟩⟩
    obtain ⟨w, rfl⟩ := hb
    apply Multiset.count_pos.mp
    rw [← hcount, hF]
    exact Nat.zero_lt_one
  have hs (δ : Q.Q) : δ ∈ o δ := (ho δ δ).mpr ⟨1, hone δ⟩
  have he (δ β : Q.Q) (hb : β ∈ o δ) : o δ = o β := by
    obtain ⟨w, rfl⟩ := (ho δ β).mp hb
    apply Finset.ext
    intro γ
    rw [ho, ho]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u * w⁻¹, by rw [hmul, hinv]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u * w, hmul u w δ⟩
  apply orbitCharacters_of_triangular T height o ho
  intro δ
  have hc (i j : Q.Q) (hj : j ∈ o i) :
      (T.weights (F δ)).count i = (T.weights (F δ)).count j := by
    obtain ⟨w, rfl⟩ := (ho i j).mp hj
    exact hcount (F δ) w i
  obtain ⟨s, hs', hsum⟩ := orbit_sum_partition o hs he (T.weights (F δ)) hc δ
    (hF δ) (irrBasis Q.Q)
  refine ⟨F δ, s, fun β ↦ ((T.weights (F δ)).count β : ℂ), ?_, ?_⟩
  · intro β hβ
    obtain ⟨hmem, hout⟩ := hs' β hβ
    exact hlower δ β hmem fun hw ↦ hout ((ho δ β).mpr hw)
  · simpa only [weightSum, Nat.cast_smul_eq_nsmul] using hsum

end BMSZ.Counting.Continuation.AV.Tensors
