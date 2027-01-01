import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The group maps the orbit into itself. -/
theorem real_orbit_map (U : K →* (V ≃ₗᵢ[ℝ] V)) (x : V) (g : K) :
    (U g) '' (Set.range fun k => U k x) ⊆ Set.range fun k => U k x := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨k, hzk⟩ := hz
  subst z
  subst y
  refine ⟨g * k, ?_⟩
  exact congrArg (fun e : V ≃ₗᵢ[ℝ] V => e x) (map_mul U g k)

end BMSZ.Theory.Paper.JAMS
