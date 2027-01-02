import CombUnipotent.Unitary.UFSelectionFirst
import CombUnipotent.Unitary.UFSelectionPreserve
import CombUnipotent.Unitary.UFSelectionModel
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Any subset with the first label adjoined has an attainable list retaining the bound. -/
theorem rayleigh_joint_induct [DecidableEq J] (b : ℕ → V → ℝ) (T : J → ℕ → V →ₗ[ℝ] V) (F : Finset J) (N : ℕ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hp : ∀ i x, 0 ≤ b i x) (ha : ∀ i x y, b i (x + y) ≤ b i x + b i y) (hs : ∀ i (s : ℝ) (x : V), b i (s • x) = |s| * b i x) (hT : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T j i x‖ ≤ M * ‖x‖) (hB : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, b i (T j i x) ≤ K * b i x) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hc : ∀ k ∈ F, ∀ j ∈ F, ∀ i, N ≤ i → ∀ x, ‖T k i (T j i x) - T j i (T k i x)‖ ≤ e i * ‖x‖) (hS : ∀ j ∈ F, ∀ i, N ≤ i → ∀ x y, ⟪T j i x, y⟫_ℝ = ⟪x, T j i y⟫_ℝ) (j₀ : J) (hj₀ : j₀ ∈ F) (c : ℝ) (hw : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ (i : ℕ) (v : V), k ≤ i ∧ ‖v‖ = 1 ∧ b i v ≤ δ ∧ c ≤ ⟪T j₀ i v, v⟫_ℝ) (E : Finset J) (hE : E ⊆ F) : ∃ a : J → ℝ, c ≤ a j₀ ∧ rayleighAttainable (rayleighFamily b T (insert j₀ E) a) := by
  classical
  revert hE
  refine Finset.induction_on E ?_ ?_
  · intro _
    obtain ⟨β, hβ, hβa⟩ :=
      rayleigh_joint_first b T F N M K hM hK hp ha hs hT hB e he hc hS j₀ hj₀ c hw
    refine ⟨fun _ => β, hβ, ?_⟩
    simpa using hβa
  · intro j E hj ih hE
    have hjF : j ∈ F := hE (Finset.mem_insert_self j E)
    have hsub : E ⊆ F := by
      intro x hx
      exact hE (Finset.mem_insert_of_mem hx)
    obtain ⟨a, ha₀, hatt⟩ := ih hsub
    have hins : insert j₀ E ⊆ F := Finset.insert_subset hj₀ hsub
    obtain ⟨d, hd₀, hdatt⟩ :=
      rayleigh_joint_preserve b T F N M K hM hK hp ha hs hT hB e he hc hS
        (insert j₀ E) hins a hatt j hjF j₀ c ha₀ (Finset.mem_insert_self j₀ E)
    refine ⟨d, hd₀, ?_⟩
    have hfin : insert j (insert j₀ E) = insert j₀ (insert j E) :=
      Finset.insert_comm j j₀ E
    rw [← hfin]
    exact hdatt

end BMSZ.Theory.Paper.JAMS
