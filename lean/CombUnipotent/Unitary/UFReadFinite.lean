import CombUnipotent.Unitary.UFReadOrbit
import CombUnipotent.Unitary.UFReadSpan
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set
open scoped Classical Topology InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- All translates of a fixed output lie in a single finite column span. -/
theorem hilbertRead_fixed_span (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (R : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hR : ∀ k x, R k x = hilbertColumnAction T U k x) (x : PiLp 2 (fun _ : I => V)) (hx : ∀ k, R k x = x) (k : K) (v : I → ℂ) :
    U k (hilbertRead v x) ∈ Submodule.span ℂ (Set.range fun i : I => x i) := by
  rw [hilbertRead_fixed_orbit T U R hR x hx k v]
  exact hilbertRead_span (T k *ᵥ v) x

end BMSZ.Theory.Paper.JAMS
