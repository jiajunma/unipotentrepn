import CombUnipotent.Theory.JAMSCompactContraction
import CombUnipotent.Theory.JAMSQuadraticAction

/-! # The positive scalar dictated by the two-row parameter -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Orbit Quadratic

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} {xs : DualPart}

theorem casimir_endomorphism (h : xs.sum = n) (hd : Family.Killed (linearValues xs) d) :
    (∑ i : Fin n, ∑ j : Fin n, d (generator i j) * d (generator j i)) =
      scalar n (linearValues xs) • (1 : Module.End ℂ V) := by
  ext v
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]
  exact Highest.casimir_action h hd v

/-- This implication leaves only the shifted minor equations to be
extracted from the annihilator. The trace and Casimir follow from (2.2). -/
theorem compact_action_sum (b : Equiv.Perm (Fin n)) (s : Fin n → ℂ)
    (hb : ∀ i, b (b i) = i) (hs : ∀ i, s (b i) = -s i) (hsq : ∀ i, s i * s i = 1)
    (h : xs.sum = n) (hd : Family.Killed (linearValues xs) d)
    (hm : Minors (unshift (fun i j ↦ d (generator i j)))) :
    let E := fun i j ↦ d (generator i j)
    (∑ i, ∑ j, (compactP b s E i j * compactP b s E i j +
      compactQ b s E i j * compactQ b s E i j)) =
        (2 * (n : ℂ) - 8 * scalar n (linearValues xs)) • (1 : Module.End ℂ V) := by
  simpa only [Fintype.card_fin] using compact_square_sum b s (fun i j ↦ d (generator i j))
    hb hs hsq (Highest.diagonal_zero h hd) hm (casimir_endomorphism h hd)

theorem minimal_scalar_positive {m : ℕ} (hm : 0 < m) :
    0 < (2 * ((m + m : ℕ) : ℂ) - 8 * scalar (m + m) (linearValues [m + m - 1, 1])).re := by
  have h : [m + m - 1, 1].sum = m + m := by
    simp only [List.sum_cons, List.sum_nil]
    omega
  have hp : ∀ x ∈ [m + m - 1, 1], 0 < x := by
    simp
    omega
  exact positive_compact_scalar _ _ (Highest.scalar_negative h hp (by simp))

end BMSZ.Theory.Paper.JAMS.Minimal
