import CombUnipotent.LeviExtension.PencilBlockImage
import CombUnipotent.LeviExtension.PencilBlockRestrict
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Strong induction proves every required power lies in the pencil matrix range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Strong induction proves every required power lies in the pencil matrix range. -/
theorem pencil_block_range (hz : z ≠ 0) (u : U) (k : ℕ) (hk : k ≤ n + 1) : (X ^ k) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) := by
  obtain ⟨htop, hnext⟩ := pencil_block_image X e n z hz u
  have H : ∀ d : ℕ, ∀ k : ℕ, n + 1 - k = d → k ≤ n + 1 →
      (X ^ k) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) := by
    intro d
    refine Nat.strong_induction_on d (fun d ih => ?_)
    intro k hkd hk'
    by_cases hkn1 : k = n + 1
    · subst k
      exact htop
    by_cases hkn : k = n
    · subst k
      exact hnext
    have hlt : k < n := by omega
    have hk2 : k + 2 ≤ n + 1 := by omega
    have hmeasure : n + 1 - (k + 2) < d := by omega
    have hmem2 : (X ^ (k + 2)) (e u) ∈
        LinearMap.range (pencilBlockMatrix X e n z) :=
      ih _ hmeasure (k + 2) rfl hk2
    exact pencil_block_restrict X e n z hz k hlt u hmem2
  exact H (n + 1 - k) k rfl hk

end BMSZ.Theory.LeviExtension.Effective
