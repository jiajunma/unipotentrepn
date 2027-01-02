import CombUnipotent.Unitary.UFWordLetter
import CombUnipotent.Unitary.UFWordEmpty
import CombUnipotent.Unitary.UFWordScalar
import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every ordered expectation tends to its scalar product with the correct phase. -/
theorem frequency_word_limit (D : ℕ → ι → V →ₗ[ℂ] V) (u : ℕ → V) (ξ : ι → ℝ) (r : ℕ) (hs : ∀ n i x y, ⟪x, D n i y⟫_ℂ = -⟪D n i x, y⟫_ℂ) (hu : ∀ n, ‖u n‖ = 1) (he : ∀ i, Tendsto (fun n : ℕ => D n i (u n) - (Complex.I * (ξ i : ℂ)) • u n) atTop (𝓝 (0))) (hb : ∀ a : List ι, a.length < r → ∃ C : ℝ, ∀ n, ‖frequencyWord (D n) (a) (u n)‖ ≤ C) : ∀ a : List ι, a.length ≤ r → Tendsto (fun n : ℕ => ⟪u n, frequencyWord (D n) (a) (u n)⟫_ℂ) atTop (𝓝 (Complex.I ^ (a).length * frequencySymbol ξ (a))) := by
  intro a
  induction a with
  | nil =>
      intro hlen
      have hfun : (fun n : ℕ => ⟪u n, frequencyWord (D n) [] (u n)⟫_ℂ) =
          (fun _ : ℕ => (1 : ℂ)) := by
        funext n
        exact frequency_word_empty (D n) (u n) (hu n)
      rw [hfun]
      have hlim : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        tendsto_const_nhds
      simpa [frequencySymbol] using hlim
  | cons i a ih =>
      intro hlen
      have ha_lt : a.length < r := by
        simp only [List.length_cons] at hlen
        omega
      have ha_le : a.length ≤ r := by
        omega
      rw [frequency_word_scalar ξ i a]
      exact frequency_word_letter
        (fun n => D n i) u
        (fun n => frequencyWord (D n) a (u n))
        (ξ i) (Complex.I ^ a.length * frequencySymbol ξ a)
        (fun n => hs n i (u n) (frequencyWord (D n) a (u n)))
        (he i) (hb a ha_lt) (ih ha_le)

end BMSZ.Theory.Paper.JAMS
