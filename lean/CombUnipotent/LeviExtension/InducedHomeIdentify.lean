import CombUnipotent.LeviExtension.InducedHomeFactor
import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The recovered coordinate agrees with every actual factorization on the group. -/
theorem levi_home_identify (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (P : Subgroup H) (r : P → X × Z) (hread : ∀ p : P, leviBlock l 1 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) = (r p).1.val ∧ leviBlock l 2 (leviHalfSkew s (s (leviBlock l 0 (ρ p.val)) * (ρ p.val))) = (r p).2.val) (p : P) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (a : X × Z) (he : ρ p.val = d * radicalChart X Z a) : r p = a := by
  have h := hread p
  rw [he] at h
  have hf := levi_home_factor l C s hs hS d hd X Z hX hZ a
  apply Prod.ext
  · exact Subtype.ext (h.1.symm.trans hf.1)
  · exact Subtype.ext (h.2.symm.trans hf.2)

end BMSZ.Theory.LeviExtension
