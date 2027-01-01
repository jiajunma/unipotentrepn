import CombUnipotent.Unitary.UFReadOrbit
import CombUnipotent.Unitary.UFReadFinite
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every projected vector admits one finite spanning family for its whole orbit. -/
theorem hilbertRead_finite_outputs (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (v : I → ℂ) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (L : V →L[ℝ] V) (hf : (∀ w, ∃ x, (∀ k, R k x = x) ∧ hilbertRead v x = L w)) : ∀ w, ∃ x : PiLp 2 (fun _ : I => V), hilbertRead v x = L w ∧ ∀ k, U k (L w) = hilbertRead (T k *ᵥ v) x ∧ U k (L w) ∈ Submodule.span ℂ (Set.range fun i : I => x i) := by
  intro w
  obtain ⟨x, hx, hxv⟩ := hf w
  refine ⟨x, hxv, ?_⟩
  intro k
  rw [← hxv]
  exact ⟨hilbertRead_fixed_orbit T U R hR x hx k v,
    hilbertRead_fixed_span T U R hR x hx k v⟩

end BMSZ.Theory.Paper.JAMS
