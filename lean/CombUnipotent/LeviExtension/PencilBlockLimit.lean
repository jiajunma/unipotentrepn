import CombUnipotent.LeviExtension.PencilBlockRange
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # All powers belong to the pencil matrix range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- All powers belong to the pencil matrix range. -/
theorem pencil_block_limit (hz : z ≠ 0) (u : U) (h : (X ^ (n+2)) (e u) = z^2 • (X ^ n) (e u)) (k : ℕ) :
    (X ^ k) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) := by
  obtain ⟨hn_top, hn_base⟩ := pencil_block_image X e n z hz u
  have B : ∀ (d : ℕ) (k₀ : ℕ), n + 1 - k₀ = d → k₀ ≤ n + 1 →
      (X ^ k₀) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) := by
    intro d
    refine Nat.strong_induction_on d (fun d ih => ?_)
    intro k₀ hd hk
    by_cases hk1 : k₀ = n + 1
    · subst k₀
      exact hn_top
    by_cases hk0 : k₀ = n
    · subst k₀
      exact hn_base
    have hlt : k₀ < n := by omega
    have hmeas : n + 1 - (k₀ + 2) < d := by omega
    have hmemk1 : (X ^ (k₀ + 2)) (e u) ∈
        LinearMap.range (pencilBlockMatrix X e n z) :=
      ih (n + 1 - (k₀ + 2)) hmeas (k₀ + 2) rfl (by omega)
    exact pencil_block_restrict X e n z hz k₀ hlt u hmemk1
  have hB : ∀ k₀ : ℕ, k₀ ≤ n + 1 →
      (X ^ k₀) (e u) ∈ LinearMap.range (pencilBlockMatrix X e n z) :=
    fun k₀ hk => B (n + 1 - k₀) k₀ rfl hk
  refine Nat.strong_induction_on k (fun k ih => ?_)
  by_cases hk : k ≤ n + 1
  · exact hB k hk
  · have hk' : n + 1 < k := by omega
    have hw : (X ^ (k - 2)) (e u) ∈
        LinearMap.range (pencilBlockMatrix X e n z) :=
      ih (k - 2) (by omega)
    set d : ℕ := k - (n + 2) with hd
    have hk_eq : k = d + (n + 2) := by omega
    have hsum : d + n = k - 2 := by omega
    have heq : (X ^ k) (e u) = z ^ 2 • (X ^ (k - 2)) (e u) := by
      calc
        (X ^ k) (e u) = (X ^ (d + (n + 2))) (e u) := by rw [hk_eq]
        _ = (X ^ d) ((X ^ (n + 2)) (e u)) := by
          rw [pow_add X d (n + 2), Module.End.mul_apply]
        _ = (X ^ d) (z ^ 2 • (X ^ n) (e u)) := by rw [h]
        _ = z ^ 2 • ((X ^ d) ((X ^ n) (e u))) := by
          simp only [map_smul]
        _ = z ^ 2 • ((X ^ (d + n)) (e u)) := by
          congr 1
          rw [← Module.End.mul_apply, ← pow_add X d n]
        _ = z ^ 2 • ((X ^ (k - 2)) (e u)) := by rw [hsum]
    rw [heq]
    exact (LinearMap.range (pencilBlockMatrix X e n z)).smul_mem (z ^ 2) hw

end BMSZ.Theory.LeviExtension.Effective
